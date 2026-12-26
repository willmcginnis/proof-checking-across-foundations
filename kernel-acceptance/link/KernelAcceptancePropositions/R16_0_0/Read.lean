/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptance.ReadFile

/-!
# The file, read from the export into definitions

By proved-core's reader, the one `proved-core verify` read files with before 0.12.0. That the list `File.decls` is what the export says is that reader's doing; the tests compare.

The export's sha256: c26208d373a26e98f0840eccde1fe7752b6134a399673fb2eb473b251c6f1c67
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#read_file "../../subjects/principia-16.0.0-b5cada2/propositions.ndjson" into KernelAcceptancePropositions.R16_0_0.File
