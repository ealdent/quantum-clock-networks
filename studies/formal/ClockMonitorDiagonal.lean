import Formal.ClockMonitorUpper

/-!
A real multiplier is a Hermitian operator. For a
probability table its diagonal action implements the
associated randomized response without a reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

open Apparatus
variable {K : Type} [Fintype K] (f : K → ℝ)
def paint : Operator K where
  toFun v i := (f i:ℂ)*v i
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

omit [Fintype K] in
theorem paint_at (v : K → ℂ) (i : K) : paint f v i = (f i:ℂ)*v i := rfl

theorem paint_sym : SymmetricOp (paint f) := by
  intro u v
  simp only [dot,paint_at,map_mul,Complex.conj_ofReal]
  exact sum_congr rfl fun _ _ => by ring

theorem paint_mean (u : K → ℂ) :
    mean (paint f) u = ∑ i, f i * Complex.normSq (u i) := by
  rw [mean,dot,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [paint_at,mul_left_comm,← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem paint_effect (g : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) : Effect (paint f) := by
  constructor
  · exact paint_sym _
  · intro u
    rw [paint_mean]
    exact sum_nonneg fun i _ => mul_nonneg (g i).1 (Complex.normSq_nonneg _)
  intro u
  rw [paint_mean]
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (Complex.normSq_nonneg _) (g i).2

theorem paint_bound (c t : ℝ) (g : ∀ i, |f i-c| ≤ t) (u : K → ℂ) :
    weight (paint f u - (c:ℂ) • u) ≤ t^2*weight u := by
  rw [weight,weight,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,paint_at,Pi.smul_apply,smul_eq_mul,← sub_mul,← Complex.ofReal_sub,
    map_mul,Complex.normSq_ofReal,← sq]
  have a := pow_le_pow_left₀ (abs_nonneg _) (g i) 2
  rw [sq_abs] at a
  exact mul_le_mul_of_nonneg_right a (Complex.normSq_nonneg _)

end ClockNetwork.Monitor
