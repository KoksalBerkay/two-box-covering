import Init

namespace TwoBox

structure Laws (R : Type) [LE R] [LT R] : Prop where
  refl : ∀ x : R, x ≤ x
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  total : ∀ a b : R, a ≤ b ∨ b ≤ a
  compl : ∀ a b : R, a ≤ b ↔ ¬ b < a
  mixL : ∀ {a b c : R}, a ≤ b → b < c → a < c
  mixR : ∀ {a b c : R}, a < b → b ≤ c → a < c

structure Gadget (I R : Type) where
  left : I → R
  right : I → R
  alo : I → R
  ahi : I → R
  blo : I → R
  bhi : I → R

variable {I R : Type} [LE R] [LT R]

def Fits (g : Gadget I R) (x z : R) : Prop :=
  (∀ i, g.left i < x → g.alo i ≤ z ∧ z ≤ g.ahi i) ∧
  (∀ j, x < g.right j → g.blo j ≤ z ∧ z ≤ g.bhi j)

def Feasible (g : Gadget I R) (x : R) : Prop := ∃ z, Fits g x z

def Forbidden (g : Gadget I R) (x : R) : Prop :=
  ∃ i j, g.left i < x ∧ x < g.right j ∧ g.bhi j < g.alo i

def Own (g : Gadget I R) (x : R) : Prop :=
  ∃ i, g.left i < x ∧ x < g.right i

private theorem memConsCases {a b : I} {xs : List I}
    (h : a ∈ b :: xs) : a = b ∨ a ∈ xs := by
  cases h with
  | head => exact Or.inl rfl
  | tail => exact Or.inr (by assumption)

private theorem finitePivot (o : Laws R) (f : I → R) (p : I → Prop)
    (l : R) (xs : List I) :
    ∃ z, l ≤ z ∧ (∀ i, i ∈ xs → p i → f i ≤ z) ∧
      (∀ b, l ≤ b → (∀ i, i ∈ xs → p i → f i ≤ b) → z ≤ b) := by
  let _ : DecidablePred p := fun i => Classical.propDecidable (p i)
  induction xs with
  | nil =>
    refine ⟨l, o.refl l, ?_, ?_⟩
    · intro i hi
      cases hi
    · intro b hb _
      exact hb
  | cons a xs ih =>
    rcases ih with ⟨z, hz, hd, hu⟩
    have oldU : ∀ b, l ≤ b → (∀ i, i ∈ a :: xs → p i → f i ≤ b) → z ≤ b := by
      intro b hb ha
      exact hu b hb (fun i hi hpi => ha i (List.Mem.tail a hi) hpi)
    by_cases ha : p a
    · rcases o.total (f a) z with h | h
      · refine ⟨z, hz, ?_, oldU⟩
        intro i hi hpi
        rcases memConsCases hi with he | ht
        · cases he
          exact h
        · exact hd i ht hpi
      · refine ⟨f a, o.trans hz h, ?_, ?_⟩
        · intro i hi hpi
          rcases memConsCases hi with he | ht
          · cases he
            exact o.refl _
          · exact o.trans (hd i ht hpi) h
        · intro b _ hb
          exact hb a (List.Mem.head xs) ha
    · refine ⟨z, hz, ?_, oldU⟩
      intro i hi hpi
      rcases memConsCases hi with he | ht
      · cases he
        exact False.elim (ha hpi)
      · exact hd i ht hpi

theorem feasibleNotForbidden (o : Laws R) (g : Gadget I R) {x : R}
    (h : Feasible g x) : ¬ Forbidden g x := by
  rcases h with ⟨z, ha, hb⟩
  rintro ⟨i, j, hi, hj, hc⟩
  exact (o.compl (g.alo i) (g.bhi j)).1
    (o.trans (ha i hi).1 (hb j hj).2) hc

theorem feasibleInBandOfNotForbidden (o : Laws R) (g : Gadget I R)
    (xs : List I) (full : ∀ i, i ∈ xs) (x l h : R) (lh : l ≤ h)
    (ha : ∀ i, g.alo i ≤ h ∧ h ≤ g.ahi i)
    (hb : ∀ j, g.blo j ≤ l ∧ l ≤ g.bhi j)
    (hn : ¬ Forbidden g x) : ∃ z, l ≤ z ∧ z ≤ h ∧ Fits g x z := by
  rcases finitePivot o g.alo (fun i => g.left i < x) l xs with
    ⟨z, hz, hd, hu⟩
  have zUpper : z ≤ h := hu h lh (fun i _ _ => (ha i).1)
  refine ⟨z, hz, zUpper, ?_, ?_⟩
  · intro i hi
    exact ⟨hd i (full i) hi, o.trans zUpper (ha i).2⟩
  · intro j hj
    refine ⟨o.trans (hb j).1 hz, ?_⟩
    apply hu (g.bhi j) (hb j).2
    intro i _ hi
    exact (o.compl (g.alo i) (g.bhi j)).2
      (fun hc => hn ⟨i, j, hi, hj, hc⟩)

theorem feasibleIff (o : Laws R) (g : Gadget I R)
    (xs : List I) (full : ∀ i, i ∈ xs) (x l h : R) (lh : l ≤ h)
    (ha : ∀ i, g.alo i ≤ h ∧ h ≤ g.ahi i)
    (hb : ∀ j, g.blo j ≤ l ∧ l ≤ g.bhi j) :
    Feasible g x ↔ ¬ Forbidden g x := by
  constructor
  · exact feasibleNotForbidden o g
  · intro hn
    rcases feasibleInBandOfNotForbidden o g xs full x l h lh ha hb hn with
      ⟨z, _, _, hz⟩
    exact ⟨z, hz⟩

omit [LE R] in
theorem ownForbidden (g : Gadget I R)
    (same : ∀ i, g.bhi i < g.alo i) {x : R} (h : Own g x) :
    Forbidden g x := by
  rcases h with ⟨i, ha, hb⟩
  exact ⟨i, i, ha, hb, same i⟩

theorem untaggedForbiddenIff (o : Laws R) (g : Gadget I R)
    (same : ∀ i, g.bhi i < g.alo i)
    (overlap : ∀ i j, g.bhi j < g.alo i → g.left j < g.right i)
    (x : R) : Forbidden g x ↔ Own g x := by
  constructor
  · rintro ⟨i, j, hix, hxj, hc⟩
    by_cases h : x < g.right i
    · exact ⟨i, hix, h⟩
    · have hrx : g.right i ≤ x := (o.compl (g.right i) x).2 h
      exact ⟨j, o.mixR (overlap i j hc) hrx, hxj⟩
  · exact ownForbidden g same

inductive ShortChain (g : Gadget I R) (first : I) : I → Prop where
  | one : ShortChain g first first
  | snoc (a b : I) : ShortChain g first a → g.left b < g.right a →
      ShortChain g first b

theorem ownOfShortChain (o : Laws R) (g : Gadget I R) {i j : I}
    (hc : ShortChain g i j) : ∀ x, g.left i < x → x ≤ g.left j → Own g x := by
  induction hc with
  | one =>
    intro x hx hy
    exact False.elim ((o.compl x (g.left i)).1 hy hx)
  | snoc a b _ adj ih =>
    intro x hx hy
    by_cases h : x ≤ g.left a
    · exact ih x hx h
    · have ha : g.left a < x := by
        by_cases h' : g.left a < x
        · exact h'
        · exact False.elim (h ((o.compl x (g.left a)).2 h'))
      exact ⟨a, ha, o.mixL hy adj⟩

theorem smallChainNoFeasible (o : Laws R) (g : Gadget I R) {i j : I}
    (chain : ShortChain g i j) {x : R} (h1 : g.left i < x) (h2 : x ≤ g.left j)
    (same : ∀ i, g.bhi i < g.alo i) : ¬ Feasible g x := by
  intro h
  exact feasibleNotForbidden o g h (ownForbidden g same (ownOfShortChain o g chain x h1 h2))

theorem taggedClashBound (o : Laws R) (g : Gadget I R) (shift slack : R → R)
    (tag : I → R) (wm : ∀ {a b : R}, a ≤ b → shift a ≤ shift b)
    (hlo : ∀ i, g.left i ≤ tag i) (hhi : ∀ i, tag i ≤ slack (g.left i))
    (clash : ∀ i j, g.bhi j < g.alo i ↔ tag j < shift (tag i)) :
    ∀ i j, g.bhi j < g.alo i → g.left j < shift (slack (g.left i)) := by
  intro i j h
  exact o.mixL (hlo j) (o.mixR ((clash i j).1 h) (wm (hhi i)))

theorem farGapNotForbidden (o : Laws R) (g : Gadget I R) (width far : R → R)
    (wm : ∀ {a b : R}, a ≤ b → width a ≤ width b)
    (fm : ∀ {a b : R}, a ≤ b → far a ≤ far b)
    (hr : ∀ i, g.right i = width (g.left i))
    (hc : ∀ i j, g.bhi j < g.alo i → g.left j < far (g.left i))
    {p q : R} (hgap : ∀ i, g.left i ≤ p ∨ q ≤ g.left i)
    (hp : width p ≤ q) (hq : far p ≤ q) : ¬ Forbidden g q := by
  rintro ⟨i, j, hi, hj, hbad⟩
  have lip : g.left i ≤ p := by
    rcases hgap i with h | h
    · exact h
    · exact False.elim ((o.compl q (g.left i)).1 h hi)
  have qlj : q ≤ g.left j := by
    rcases hgap j with h | h
    · have rjq : g.right j ≤ q := by
        rw [hr j]
        exact o.trans (wm h) hp
      exact False.elim ((o.compl (g.right j) q).1 rjq hj)
    · exact h
  have ljq : g.left j < q := o.mixR (hc i j hbad) (o.trans (fm lip) hq)
  exact (o.compl q (g.left j)).1 qlj ljq

theorem taggedFarGapFeasible (o : Laws R) (g : Gadget I R)
    (xs : List I) (full : ∀ i, i ∈ xs) (l h : R) (lh : l ≤ h)
    (ha : ∀ i, g.alo i ≤ h ∧ h ≤ g.ahi i)
    (hb : ∀ j, g.blo j ≤ l ∧ l ≤ g.bhi j)
    (shift slack : R → R) (tag : I → R)
    (wm : ∀ {a b : R}, a ≤ b → shift a ≤ shift b)
    (sm : ∀ {a b : R}, a ≤ b → slack a ≤ slack b)
    (hr : ∀ i, g.right i = shift (g.left i))
    (hlo : ∀ i, g.left i ≤ tag i) (hhi : ∀ i, tag i ≤ slack (g.left i))
    (clash : ∀ i j, g.bhi j < g.alo i ↔ tag j < shift (tag i))
    {p q : R} (hgap : ∀ i, g.left i ≤ p ∨ q ≤ g.left i)
    (hp : shift p ≤ q) (hq : shift (slack p) ≤ q) : Feasible g q := by
  have fm : ∀ {a b : R}, a ≤ b → shift (slack a) ≤ shift (slack b) := by
    intro a b hab
    exact wm (sm hab)
  have notBad : ¬ Forbidden g q :=
    farGapNotForbidden o g shift (fun y => shift (slack y)) wm fm hr
      (taggedClashBound o g shift slack tag wm hlo hhi clash) hgap hp hq
  exact (feasibleIff o g xs full q l h lh ha hb).2 notBad

#print axioms feasibleIff
#print axioms untaggedForbiddenIff
#print axioms smallChainNoFeasible
#print axioms taggedFarGapFeasible
end TwoBox
