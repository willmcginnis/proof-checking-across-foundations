/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The round-trip check of the generated `BoundedFragmentLink.FirstSubject.decls`.
Run by this project's unpublished link harness with `lake env lean` (not part of any library):
it writes `serDecls FirstSubject.decls` (the canonical expanded text) to the file named by
FIRST_SUBJECT_ROUNDTRIP_OUT; the script compares it byte for byte with the generator's text of the
reader's own output.
-/
import BoundedFragmentLink.FirstSubject.Decls
import BoundedFragmentLink.FirstSubject.Print

#eval show IO Unit from do
  let some out ← IO.getEnv "FIRST_SUBJECT_ROUNDTRIP_OUT"
    | throw (IO.userError "ROUNDTRIP FIRST_SUBJECT_ROUNDTRIP_OUT is not set")
  let t0 ← IO.monoMsNow
  let ds := BoundedFragmentLink.FirstSubject.decls
  let s := BoundedFragmentLink.FirstSubjectPrint.serDecls ds
  IO.FS.writeFile out s
  let t1 ← IO.monoMsNow
  IO.println s!"ROUNDTRIP wrote {out}: decls={ds.length} chars={s.length} ms={t1 - t0}"
