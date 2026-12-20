import Formal.ClockOnsetSchedule
import Formal.ClockFiniteDialResult

/-!
One conserved joint measurement realizes the earlier tests and the target. Use joint probabilities directly so the denominator cost remains explicit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Stationary Reservoir
variable {X A L : Type} [Fintype X] [Fintype A]
variable {a b h x y : ℝ}
variable {F K : Operator X} {M : L → Operator X} {R : Rule levels a A}

def Reports (R : Rule levels a A) (F : Operator X) (B : Bands K levels)
    (b : ℝ) (M : L → Operator X) (T : A × L → Operator (X × Fin 28)) :=
  ∀ e u, Eigen F e u → ∀ k j, mean (T (k,j)) (mark B u) =
    R.prob k * mean (M j) (flow B a b (R.time k) u)

def Earlier (R : Rule levels a A) (x y : ℝ) (k : A) :=
  R.time k ∈ Set.Ico x y ∧ 1/555770 ≤ R.prob k

theorem divide {p x y ε : ℝ} (l : 1/555770 ≤ p) (v : |p*x-p*y| ≤ ε) :
    |x-y| ≤ 555770*ε := by
  rw [← mul_sub,abs_mul,abs_of_pos ((by norm_num : (0:ℝ) < 1/555770).trans_le l)] at v
  linarith [mul_le_mul_of_nonneg_right l (abs_nonneg (x-y))]

variable {B : Bands K levels} {T : A × L → Operator (X × Fin 28)}

theorem Reports.control (u : Reports R F B b M T) (r : Grid R x y h)
    {i : L} (s : SymmetricOp (M i)) {v w : X → ℂ} {e f ε : ℝ}
    (p : Eigen F e v) (q : Eigen F f w)
    (d : ∀ k, Earlier R x y k →
      |mean (T (k,i)) (mark B v) - mean (T (k,i)) (mark B w)| ≤ ε)
    (t : ℝ) :
    |mean (M i) (flow B a b t v) - mean (M i) (flow B a b t w)| ≤
      conditionNumber (beats a) h * (555770*ε) := by
  apply r.uniform (clock_frequency B s v a b) (clock_frequency B s w a b) _ t
  intro k l g
  have c := d k ⟨l,g⟩
  rw [u _ _ p,u _ _ q] at c
  exact divide g c

theorem Reports.forces (u : Reports R F B b M T) (r : Grid R x y h)
    {i : L} (s : SymmetricOp (M i)) {v w : X → ℂ} {e f : ℝ}
    (p : Eigen F e v) (q : Eigen F f w)
    (d : ∀ k, Earlier R x y k →
      mean (T (k,i)) (mark B v) = mean (T (k,i)) (mark B w)) (t : ℝ) :
    mean (M i) (flow B a b t v) = mean (M i) (flow B a b t w) := by
  have l := u.control r s p q (ε:=0) (fun k l => by simp only [d k l,sub_self,abs_zero,le_refl]) t
  simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using l

end ClockNetwork.Onset
