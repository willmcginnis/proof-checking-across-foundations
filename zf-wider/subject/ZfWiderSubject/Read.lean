/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0.
-/
import KernelAcceptance.ReadFile

/-!
# The 188 propositions of ✱2 to ✱5 with all they use, read from the export into definitions

`export/star2-5.ndjson`: cut from the export of release 16.0.0 of the Principia formalization (commit b5cada2), nothing swapped, strings kept: 659 records. By proved-core's reader, as
kernel-acceptance/link/KernelAcceptancePropositions/R16_0_0/Read.lean. That the list `File.decls` is what the export says is that reader's doing, and is not proved here.

The export's sha256: fcc14705922afef7597f80b391446db910cb830fc25cf03dfc111a78bd128a13
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#read_file "export/star2-5.ndjson" into ZfWiderSubject.File
