#!/usr/bin/env python3
"""Tests of mmlib 0.2.0's $d reading and of axiom_dependence.py 0.1.0, on a small file with known answers.
usage: python3 -I test_mmlib_and_axiom_dependence.py   (standard library only; exit 0 = pass)"""
import os, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import axiom_dependence, mmlib  # noqa: E402

SMALL = """$c ( ) -> wff |- $.  $v p q r $.
wp $f wff p $. wq $f wff q $. wr $f wff r $.
wi $a wff ( p -> q ) $.
${ $d p q r $. ax-1 $a |- ( p -> q ) $. $}
ax-2 $a |- ( p -> p ) $.
${ mp.1 $e |- p $. mp.2 $e |- ( p -> q ) $. ax-mp $a |- q $. $}
a $p |- ( p -> p ) $= wp ax-2 $.
${ $d p q $. b $p |- ( p -> q ) $= ( ax-1 ) ABC $. $}
c $p |- ( p -> p ) $= ( a ) AB $.
${ $d p q $. d $p |- ( p -> q ) $= ( wi c b ax-mp ) AACABCADAACABCEF $. $}
"""


class Tests(unittest.TestCase):
    def setUp(self):
        self.db = mmlib.DB(SMALL, allow_d=True)

    def test_dv_refused_by_default(self):
        with self.assertRaises(mmlib.MMError):
            mmlib.DB(SMALL)

    def test_dv_pairs_are_the_mandatory_ones_in_scope(self):
        self.assertEqual(self.db.stmts["ax-1"].dvs, {frozenset("pq")})      # r is not in the statement
        self.assertEqual(self.db.stmts["ax-2"].dvs, frozenset())            # the block has ended

    def test_closure(self):
        direct, closure, ok = axiom_dependence.closures(self.db)
        self.assertEqual(ok, 4)
        self.assertEqual(closure, {"a": {"ax-2"}, "b": {"ax-1"}, "c": {"ax-2"}, "d": {"wi", "ax-1", "ax-2", "ax-mp"}})
        self.assertEqual(direct["d"], {"wi", "c", "b", "ax-mp"})

    def test_chain(self):
        direct, closure, _ = axiom_dependence.closures(self.db)
        self.assertEqual(axiom_dependence.chain(direct, closure, "d", "ax-2"), ["d", "c", "a", "ax-2"])
        self.assertIsNone(axiom_dependence.chain(direct, closure, "c", "ax-1"))


if __name__ == "__main__":
    unittest.main()
