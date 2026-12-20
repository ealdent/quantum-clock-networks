import Formal.ClockOddPeakCosine

/-!
An absolute bound on every occupied deviation from the mean controls the first possible odd moment. The dimension and energy degeneracies play no role in the inequality.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPeak
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}
open Real (cos sin arccos)
open scoped Real
open scoped ComplexConjugate
variable {θ : X → ℝ} {R : ℝ}

theorem identity (h : Quiet p (cosLevels θ) k) :
    ∑ i, p i * cos (((2*k+1:ℕ):ℝ)*θ i) =
      (2:ℝ)^(2*k) * OddLag.moment p (cosLevels θ) (2*k+1) := by
  simpa only [harmonicSum,pow_zero,mul_one,Nat.add_sub_cancel] using
    (leading (j:=0) (n:=2*k+1) h (Nat.zero_add _))

theorem unit (v : ∀ i, 0 ≤ p i) (w : ∑ i, p i = 1)
    (h : Quiet p (cosLevels θ) k) :
    |OddLag.moment p (cosLevels θ) (2*k+1)| ≤ 1/(2:ℝ)^(2*k) := by
  have a : |∑ i, p i * cos (((2*k+1:ℕ):ℝ)*θ i)| ≤ ∑ i, p i := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (v i)]
    exact mul_le_of_le_one_right (v i) (Real.abs_cos_le_one _)
  rw [identity h,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(2*k)),w,mul_comm] at a
  exact (le_div_iff₀ (by positivity)).mpr a

theorem rescale (p f : X → ℝ) (R : ℝ) (n : ℕ) :
    OddLag.moment p (fun i => f i/R) n = OddLag.moment p f n / R^n := by
  simp only [OddLag.moment,div_pow,← mul_div_assoc,sum_div]

theorem bound (v : ∀ i, 0 ≤ p i) (w : ∑ i, p i = 1)
    (h : Quiet p f k) (y : 0 < R) (r : ∀ i, |f i| ≤ R) :
    |OddLag.moment p f (2*k+1)| ≤ R^(2*k+1)/(2:ℝ)^(2*k) := by
  let θ := fun i => arccos (f i/R)
  have e : cosLevels θ = fun i => f i/R := by
    funext i
    have a : |f i/R| ≤ 1 := by rw [abs_div,abs_of_pos y,div_le_one y];exact r i
    exact Real.cos_arccos (abs_le.mp a).1 (abs_le.mp a).2
  have g : Quiet p (cosLevels θ) k := by
    intro j b
    rw [e,rescale,h j b,zero_div]
  have a := unit v w g
  rw [e,rescale,abs_div,abs_of_pos (pow_pos y _),div_le_iff₀ (pow_pos y _),
    div_mul_eq_mul_div,one_mul] at a
  exact a

theorem occupied (v : ∀ i, 0 ≤ p i) (w : ∑ i, p i = 1)
    (h : Quiet p f k) (y : 0 < R) (r : ∀ i, p i ≠ 0 → |f i| ≤ R) :
    |OddLag.moment p f (2*k+1)| ≤ R^(2*k+1)/(2:ℝ)^(2*k) := by
  let g := fun i => if p i = 0 then 0 else f i
  have e (n) : OddLag.moment p g n = OddLag.moment p f n := by
    apply sum_congr rfl
    intro i _
    by_cases q : p i = 0 <;> simp [g,q]
  rw [← e]
  apply bound v w _ y
  · intro i
    by_cases q : p i = 0
    · simp [g,q,y.le]
    simpa [g,q] using r i q
  intro j u
  rw [e,h j u]

end ClockNetwork.OddPeak
