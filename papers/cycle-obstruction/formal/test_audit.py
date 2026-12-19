"""Regression checks for audit.py. Run with python3 -m unittest in formal/."""
import unittest

from audit import check_output, declarations


class AuditTests(unittest.TestCase):
    def test_inline_placeholders_and_axioms(self):
        for line in ("theorem t : True := by sorry", "example : True := by admit",
                     "private axiom x : True", "def x := sorryAx Nat true"):
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, "on line 2"):
                declarations("lemma valid : True := trivial\n" + line)

    def test_comments_strings_and_identifiers(self):
        src = '''
        /- theorem hidden /- admit -/ sorry -/
        namespace A
        -- axiom hidden
        def note := "sorry -- /-"
        lemma sorryFree : True := trivial
        namespace B
        theorem ok' : True := by /- admit -/ trivial
        end B
        end A
        '''
        self.assertEqual(declarations(src), ["A.sorryFree", "A.B.ok'"])
        with self.assertRaisesRegex(ValueError, "Forbidden sorry"):
            declarations(src + "theorem t : True := by /- comment -/ sorry")

    def test_require_exact_reports_and_standard_axioms(self):
        clean = "'ok' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        check_output(["ok"], clean)
        check_output(["ok'"], "'ok'' does not depend on any axioms\n")
        for out in ("", clean * 2, clean.replace("ok", "other"), clean + "warning: message",
                    clean.replace("propext", "extra"), clean.replace("propext", "sorryAx")):
            with self.subTest(out=out), self.assertRaises(ValueError):
                check_output(["ok"], out)
