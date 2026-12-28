import Budget
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- **The quiet state of one gravitational wave.** Schrödinger's equation carries it along. It is fixed by two numbers x and y, the spread of the field and of the momentum. Its mean energy
   is m = α |x|² + β |y|². This file shows that the mean energy falls at least as fast as the energy of light does. -/
namespace Amplitude
open Complex Set

/-- The two numbers of the quiet state at all sizes from S on. α₀ and β₀ are the strengths of the kinetic and of the potential energy. -/
structure Mode (k S α₀ β₀ : ℝ) (x y : ℝ → ℂ) : Prop where
  S0 : 0 < S
  α0 : 0 ≤ α₀
  β0 : 0 ≤ β₀
  dx : ∀ s, S ≤ s → HasDerivAt x ((k * s * (β₀ * s ^ (-(4 / 3) : ℝ)) : ℝ) * y s) s
  dy : ∀ s, S ≤ s → HasDerivAt y (-((k * s * (α₀ * s ^ (-4 : ℝ)) : ℝ) * x s)) s
  start : x S * (starRingEnd ℂ) (y S) - (starRingEnd ℂ) (x S) * y S = -I

variable {k S α₀ β₀ : ℝ} {x y : ℝ → ℂ}

noncomputable def al (α₀ s : ℝ) : ℝ := α₀ * s ^ (-4 : ℝ)
noncomputable def be (β₀ s : ℝ) : ℝ := β₀ * s ^ (-(4 / 3) : ℝ)
/-- The mean energy. -/
noncomputable def mean (α₀ β₀ : ℝ) (x y : ℝ → ℂ) (s : ℝ) : ℝ := al α₀ s * normSq (x s) + be β₀ s * normSq (y s)
noncomputable def mean' (α₀ β₀ : ℝ) (x y : ℝ → ℂ) (s : ℝ) : ℝ := -(4 / s) * (al α₀ s * normSq (x s)) - 4 / 3 / s * (be β₀ s * normSq (y s))

theorem rate (c p : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s : ℝ => c * s ^ p) (p / s * (c * s ^ p)) s := by
  refine ((Wavelength.power_rate p hs).const_mul c).congr_deriv ?_
  rw [Real.rpow_sub hs, Real.rpow_one]; ring

theorem al_rate (α₀ : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (al α₀) (-(4 / s) * al α₀ s) s := (rate α₀ (-4) hs).congr_deriv (by unfold al; ring)
theorem be_rate (β₀ : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (be β₀) (-(4 / 3 / s) * be β₀ s) s := (rate β₀ (-(4 / 3)) hs).congr_deriv (by unfold be; ring)

theorem conj_rate {z : ℝ → ℂ} {z' : ℂ} {s : ℝ} (h : HasDerivAt z z' s) : HasDerivAt (fun s => (starRingEnd ℂ) (z s)) ((starRingEnd ℂ) z') s :=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

theorem sq_rate {z : ℝ → ℂ} {z' : ℂ} {s : ℝ} (h : HasDerivAt z z' s) : HasDerivAt (fun s => normSq (z s)) (2 * ((z s).re * z'.re + (z s).im * z'.im)) s := by
  have h1 := reCLM.hasFDerivAt.comp_hasDerivAt s ((conj_rate h).mul h)
  have e : (fun s => normSq (z s)) = fun s => reCLM ((starRingEnd ℂ) (z s) * z s) := by
    funext s; rw [reCLM_apply, normSq_eq_conj_mul_self.symm, ofReal_re]
  rw [e]
  refine h1.congr_deriv ?_
  simp only [reCLM_apply, add_re, mul_re, conj_re, conj_im]; ring

/-- The two numbers stay independent. This is Heisenberg's relation between the field and the momentum. -/
theorem conserved (h : Mode k S α₀ β₀ x y) {s : ℝ} (hs : S ≤ s) : x s * (starRingEnd ℂ) (y s) - (starRingEnd ℂ) (x s) * y s = -I := by
  have d : ∀ t, S ≤ t → HasDerivAt (fun s => x s * (starRingEnd ℂ) (y s) - (starRingEnd ℂ) (x s) * y s) 0 t := fun t ht => by
    refine (((h.dx t ht).mul (conj_rate (h.dy t ht))).sub ((conj_rate (h.dx t ht)).mul (h.dy t ht))).congr_deriv ?_
    simp only [map_neg, map_mul, conj_ofReal]; ring
  rw [← h.start]
  exact constant_of_has_deriv_right_zero (fun t ht => (d t ht.1).continuousAt.continuousWithinAt) (fun t ht => (d t ht.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩

theorem mean_rate (h : Mode k S α₀ β₀ x y) {s : ℝ} (hs : S ≤ s) : HasDerivAt (mean α₀ β₀ x y) (mean' α₀ β₀ x y s) s := by
  have p := h.S0.trans_le hs
  refine (((al_rate α₀ p).mul (sq_rate (h.dx s hs))).add ((be_rate β₀ p).mul (sq_rate (h.dy s hs)))).congr_deriv ?_
  unfold mean' al be
  simp only [neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring

section
variable (α0 : 0 ≤ α₀) (β0 : 0 ≤ β₀)
include α0 β0

theorem mean0 {s : ℝ} (hs : 0 < s) : 0 ≤ al α₀ s ∧ 0 ≤ be β₀ s ∧ 0 ≤ mean α₀ β₀ x y s ∧ 0 ≤ -mean' α₀ β₀ x y s ∧ -mean' α₀ β₀ x y s ≤ 4 / s * mean α₀ β₀ x y s ∧ mean' α₀ β₀ x y s ≤ -(4 / 3 / s) * mean α₀ β₀ x y s := by
  have a : 0 ≤ al α₀ s := by unfold al; positivity
  have b : 0 ≤ be β₀ s := by unfold be; positivity
  have a1 := mul_nonneg a (normSq_nonneg (x s))
  have b1 := mul_nonneg b (normSq_nonneg (y s))
  refine ⟨a, b, add_nonneg a1 b1, ?_⟩
  unfold mean mean'
  set A := al α₀ s * normSq (x s)
  set B := be β₀ s * normSq (y s)
  have a2 : 0 ≤ A / s := by positivity
  have b2 : 0 ≤ B / s := by positivity
  have e1 : -(4 / s) * A - 4 / 3 / s * B = -4 * (A / s) - 4 / 3 * (B / s) := by ring
  have e2 : 4 / s * (A + B) = 4 * (A / s) + 4 * (B / s) := by ring
  have e3 : -(4 / 3 / s) * (A + B) = -(4 / 3) * (A / s) - 4 / 3 * (B / s) := by ring
  rw [e1, e2, e3]
  exact ⟨by linarith, by linarith, by linarith⟩
end

/-- **The mean energy falls at least like the size to the power -4/3.** -/
theorem falls (h : Mode k S α₀ β₀ x y) {s : ℝ} (hs : S ≤ s) : mean α₀ β₀ x y s ≤ S ^ (4 / 3 : ℝ) * mean α₀ β₀ x y S * s ^ (-(4 / 3) : ℝ) := by
  have p := h.S0.trans_le hs
  have d : ∀ t, S ≤ t → HasDerivAt (fun t => t ^ (4 / 3 : ℝ) * mean α₀ β₀ x y t) (t ^ (4 / 3 : ℝ) * (4 / 3 / t * mean α₀ β₀ x y t + mean' α₀ β₀ x y t)) t := fun t ht => by
    have := (rate 1 (4 / 3) (h.S0.trans_le ht)).mul (mean_rate h ht)
    simp only [one_mul] at this
    exact this.congr_deriv (by ring)
  have anti : AntitoneOn (fun t => t ^ (4 / 3 : ℝ) * mean α₀ β₀ x y t) (Ici S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici S) (fun t ht => (d t ht).continuousAt.continuousWithinAt) (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht := interior_subset ht
    have q := h.S0.trans_le ht
    rw [(d t ht).deriv]
    have := (mean0 h.α0 h.β0 (x := x) (y := y) q).2.2.2.2.2
    have : 4 / 3 / t * mean α₀ β₀ x y t + mean' α₀ β₀ x y t ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg q.le _) this
  have k := anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have e : s ^ (4 / 3 : ℝ) * s ^ (-(4 / 3) : ℝ) = 1 := by rw [← Real.rpow_add p]; norm_num
  calc _ = s ^ (4 / 3 : ℝ) * mean α₀ β₀ x y s * s ^ (-(4 / 3) : ℝ) := by linear_combination -(mean α₀ β₀ x y s) * e
    _ ≤ _ := mul_le_mul_of_nonneg_right k (Real.rpow_nonneg p.le _)

/-- The strengths are limited by the mean energy. -/
theorem weak {a b : ℝ} {u v : ℂ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (e : u * (starRingEnd ℂ) v - (starRingEnd ℂ) u * v = -I) : a * b ≤ (a * normSq u + b * normSq v) ^ 2 := by
  have h := congrArg im e
  simp only [sub_im, mul_im, conj_re, conj_im, neg_im, I_im] at h
  have k : 1 ≤ 4 * (normSq u * normSq v) := by
    rw [normSq_apply, normSq_apply]; nlinarith [sq_nonneg (u.re * v.re + u.im * v.im)]
  have := mul_le_mul_of_nonneg_left k (mul_nonneg a0 b0)
  nlinarith [sq_nonneg (a * normSq u - b * normSq v)]

#print axioms conserved
#print axioms mean_rate
#print axioms falls
#print axioms weak
end Amplitude
