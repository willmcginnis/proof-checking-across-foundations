/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0.
-/
import ZfWiderSubject.Store

/-!
# The records 440 to 658

The untrusted producer writes a derivation for each, and Lean's kernel checks it (`#check_records`). No part needs another.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#check_records ZfWiderSubject.File.recs from 440 to 659 into ZfWiderSubject.File
