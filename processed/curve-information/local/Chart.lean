import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Real Finset
namespace CurveChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram (x y h : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hh : ‖h‖ = 1)
    (s t c : ℝ) (hs : inner ℝ x h = s) (ht : inner ℝ y h = t)
    (hc : inner ℝ x y = c) :
    s^2 + t^2 - 2*s*t*c ≤ 1 - c^2 := by
  have p := abs_real_inner_le_norm (x - c • y) (h - t • y)
  have q := sq_le_sq.mpr (p.trans (le_abs_self _))
  rw [mul_pow,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq, hs,ht,hc,hy,
    norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm y h,ht,hc,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,hy,hx,hh,mul_one,mul_one,sq_abs,sq_abs] at q
  linarith

/-- Central projection of consecutive vectors is Lipschitz in tan(coordinate).
The real Hilbert space may be the realification of a complex space. -/
theorem step (x y h : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hh : ‖h‖ = 1)
    (s t u v : ℝ) (hs : inner ℝ x h = s) (ht : inner ℝ y h = t)
    (hs' : cos u ≤ s) (ht' : cos v ≤ t) (hc : cos (v-u) ≤ inner ℝ x y)
    (hu : 0 < cos u) (hv : 0 < cos v) (hl : 0 ≤ v-u) (hr : v-u ≤ π/2) :
    ‖t⁻¹ • y - s⁻¹ • x‖ ≤ tan v - tan u := by
  have a := hu.trans_le hs'
  have b := hv.trans_le ht'
  have hsin := sin_nonneg_of_nonneg_of_le_pi hl (by linarith [pi_pos])
  have hcos := cos_nonneg_of_mem_Icc (show v-u ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith [pi_pos],hr⟩)
  have g := gram x y h hx hy hh s t _ hs ht rfl
  have g' : s^2 + t^2 - 2*s*t*inner ℝ x y ≤ sin (v-u)^2 := by
    nlinarith [sin_sq_add_cos_sq (v-u)]
  have p : ‖t⁻¹ • y - s⁻¹ • x‖^2 ≤ (sin (v-u) / (s*t))^2 := by
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      hy,hx,mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm x y]
    field_simp
    linarith
  calc
    _ ≤ sin (v-u)/(s*t) := by nlinarith [div_nonneg hsin (mul_pos a b).le]
    _ ≤ sin (v-u)/(cos u*cos v) := div_le_div_of_nonneg_left hsin
      (mul_pos hu hv) (mul_le_mul hs' ht' hv.le a.le)
    _ = tan v - tan u := by
      rw [sin_sub,tan_eq_sin_div_cos,tan_eq_sin_div_cos]; field_simp

/-- A contraction whose columns u annihilate q has bounded prefix sums. -/
theorem cutBound (n i : ℕ) (u : ℕ → E) (q : ℕ → ℝ) (Q : ℝ) (i_le : i ≤ n+1)
    (kill : ∑ j ∈ range (n+1), q j • u j = 0)
    (contr : ∀ w : ℕ → ℝ, ‖∑ j ∈ range (n+1), w j • u j‖^2 ≤
        ∑ j ∈ range (n+1), w j ^ 2)
    (mass : ∑ j ∈ range (n+1), q j ^ 2 ≤ Q^2) (hQ : 0 ≤ Q) :
    ‖∑ j ∈ range i, q j • u j‖ ≤ Q/2 := by
  let w := fun j => if j < i then q j else -q j
  have a : ∀ j, w j^2 = q j^2 := by intro j; unfold w; split <;> ring
  have k : ∀ j, w j • u j = (if j < i then (2:ℝ) • (q j • u j) else 0)
      - q j • u j := by
    intro j
    unfold w
    split <;> simp [two_smul]
  have h := contr w
  simp_rw [a,k,sum_sub_distrib,kill,sub_zero,←sum_filter] at h
  have f : ((range (n+1)).filter (fun j => j < i)) = range i := by
    ext j; simp; omega
  rw [f,← smul_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  nlinarith [h.trans mass]

theorem abel (n : ℕ) (u y : ℕ → E) (q : ℕ → ℝ) :
    (∑ i ∈ range (n+1), inner ℝ (q i • u i) (y i)) =
      inner ℝ (∑ j ∈ range (n+1), q j • u j) (y n) +
      ∑ i ∈ range n, inner ℝ (∑ j ∈ range (i+1), q j • u j) (y i - y (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ _ (n+1),sum_range_succ (fun i => inner ℝ (∑ j ∈ range (i+1), q j • u j) (y i - y (i+1))) n,
      inner_add_left,inner_sub_right]
    ring

/-- Finite dual inequality. The polar factor composed with projection away
from q is a valid test and extracts at least the singular tail. -/
theorem dual (n : ℕ) (u y : ℕ → E) (q f : ℕ → ℝ) (Q : ℝ)
    (kill : ∑ j ∈ range (n+1), q j • u j = 0)
    (contr : ∀ w : ℕ → ℝ, ‖∑ j ∈ range (n+1), w j • u j‖^2 ≤
        ∑ j ∈ range (n+1), w j ^ 2)
    (mass : ∑ j ∈ range (n+1), q j ^ 2 ≤ Q^2) (hQ : 0 ≤ Q)
    (distance : ∀ i ∈ range n, ‖y (i+1) - y i‖ ≤ f (i+1) - f i) :
    (∑ i ∈ range (n+1), inner ℝ (q i • u i) (y i)) ≤ Q/2 * (f n - f 0) := by
  rw [abel n u y q, kill, inner_zero_left,zero_add,← sum_range_sub f n, Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have t := cutBound n (i+1) u q Q (by have := mem_range.mp hi; omega)
    kill contr mass hQ
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_sub_rev (y i)]
  exact mul_le_mul t (distance i hi) (norm_nonneg _) (by positivity)

/-- A single finite certificate combining the geometry and the dual inequality.
Inputs record the scalar products with a midpoint and the knot coordinates. -/
theorem chart (n : ℕ) (x u : ℕ → E) (h : E) (s v q : ℕ → ℝ) (Q a : ℝ)
    (hh : ‖h‖ = 1) (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∀ i, inner ℝ (x i) h = s i)
    (hl : ∀ i, cos (v i) ≤ s i) (hp : ∀ i, 0 < cos (v i))
    (hc : ∀ i ∈ range n, cos (v (i+1) - v i) ≤ inner ℝ (x i) (x (i+1)))
    (hd : ∀ i ∈ range n, v (i+1) - v i ∈ Set.Icc (0:ℝ) (π/2))
    (first : v 0 = -a) (last : v n = a)
    (kill : ∑ j ∈ range (n+1), q j • u j = 0)
    (contr : ∀ w : ℕ → ℝ, ‖∑ j ∈ range (n+1), w j • u j‖^2 ≤
        ∑ j ∈ range (n+1), w j ^ 2)
    (mass : ∑ j ∈ range (n+1), q j ^ 2 ≤ Q^2) (hQ : 0 ≤ Q) :
    (∑ i ∈ range (n+1), inner ℝ (q i • u i) ((s i)⁻¹ • x i)) ≤ Q * tan a := by
  have b := dual n u (fun i => (s i)⁻¹ • x i) q (fun i => tan (v i))
    Q kill contr mass hQ (fun i hi => step _ _ _ (hx i) (hx (i+1)) hh
      _ _ _ _ (hs i) (hs (i+1)) (hl i) (hl (i+1)) (hc i hi) (hp i) (hp (i+1))
        (hd i hi).1 (hd i hi).2)
  dsimp only at b
  rw [first,last,tan_neg] at b
  linarith

#print axioms gram
#print axioms step
#print axioms cutBound
#print axioms abel
#print axioms dual
#print axioms chart
end CurveChart
