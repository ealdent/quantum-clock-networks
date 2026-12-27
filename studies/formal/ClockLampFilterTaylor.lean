import Formal.ClockLampFilterHorner
import Formal.ClockWindowCertRound

/-!
Evaluate Taylor polynomials for a complex phase on a
rational argument. The common coefficient denominator
is a factorial and all divisions here are exact.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampDirection

def term (n k : ℕ) : Gaussian := ((n.factorial/k.factorial:ℕ),0)

theorem term_val {n k : ℕ} (h : k ≤ n) :
    frac (term n k) n.factorial = 1/(k.factorial:ℂ) := by
  have d : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have e : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  simp only [frac,term,value,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]
  rw [div_eq_div_iff e d,one_mul]
  exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)

theorem phase (m : ℤ) {d : ℤ} (p : 0 < d) (n : ℕ) :
    frac (poly (term n) (0,m) d n) ((n.factorial:ℤ)*d^n) =
    WindowCert.expansion n ((m:ℝ)/d) := by
  rw [evaluate _ _ p,WindowCert.expansion]
  have v : frac (0,m) d = (((m:ℝ)/d:ℝ):ℂ)*Complex.I := by
    simp [frac,value]
    ring
  apply sum_congr rfl
  intro k j
  rw [term_val (mem_range.mp j).le,v]
  ring

def Q : ℤ := 10^12

def approx (e : Edge) := (residue e:ℝ)/mesh

theorem mesh_pos : 0 < mesh := by decide

theorem Q_pos : 0 < Q := by decide

end ClockNetwork.LampFilter
