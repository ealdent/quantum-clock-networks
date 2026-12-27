import Formal.ClockOffsetFlags

/-!
The common local constraints are independent of the source
vectors. A joint initialization term fixes the ready state.
The four side terms apply one bank control at a time.
A single joint comparison fills the separate pointer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

inductive Rule
  | initial | aFirst | bFirst | aSecond | bSecond | compare | early | missingA | missingB
  deriving Fintype, DecidableEq

variable (A B : Family (ZMod d) X) (p : Choice d)
abbrev Section (d : ℕ) (X : Type) := Flags → Device d X → ℂ
def initialState := signal A B 0 0

def residual (r : Section d X) : Rule → Device d X → ℂ
  | .initial => r start - dot (initialState A B) (r start) • initialState A B
  | .aFirst => r onlyA - first A p.1 (r start)
  | .bFirst => r onlyB - second B p.2 (r start)
  | .aSecond => r both - first A p.1 (r onlyB)
  | .bSecond => r both - second B p.2 (r onlyA)
  | .compare => r stored - write (offsets A B) (r both)
  | .early => r (false,false,true)
  | .missingA => r (false,true,true)
  | .missingB => r (true,false,true)

def Compatible (r : Section d X) := ∀ a, residual A B p r a = 0
def Common (u : Space d X → ℂ) := ∀ p, Compatible A B p (row u p)

theorem scaled (r : Section d X) (c : ℂ) (a : Rule) :
    residual A B p (c • r) a = c • residual A B p r a := by
  cases a <;> simp only [residual,Pi.smul_apply,map_smul,smul_sub,Selection.dot_scale_r,mul_smul]

theorem added (r w : Section d X) (a : Rule) :
    residual A B p (r+w) a = residual A B p r a + residual A B p w a := by
  cases a <;> simp only [residual,Pi.add_apply,map_add,Selection.dot_add_r,add_smul] <;> abel

theorem answer_zero : Compatible A B p (answer A B p) := by
  have g : dot (initialState A B) (initialState A B) = 1 := by
    rw [dot_self,initialState,signal_unit,Complex.ofReal_one]
  rw [initialState] at g
  intro a
  cases a <;> simp [residual,start,onlyA,onlyB,both,stored,answer,valid,lag,record,
    initialState,first_signal,second_signal,read_signal,g,sub_eq_add_neg,add_comm]

end ClockNetwork.Offset
