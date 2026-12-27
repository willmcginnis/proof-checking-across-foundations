/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0.
-/
import ZfWiderSubject.Read

/-!
# The environment after each record, written out

Nothing here says that a record is right; that is the parts.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#store_file ZfWiderSubject.File.recs into ZfWiderSubject.File
