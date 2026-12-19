#!/bin/sh
set -eu
cd "$(dirname "$0")"
"${LEAN:-lean}" -t 0 -DwarningAsError=true TwoBox.lean
python3 check.py
