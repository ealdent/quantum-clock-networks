import TorusGravitonSequenceBase

/-! # Uniform bounds for the record law and the post-measurement state -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

open Sample (ev ev_eq)
open Finset

theorem ev_diff (hc : ‖M‖ ≤ 1) (v w : Hilbert) :
    |ev v M - ev w M| ≤ ‖v-w‖ * ‖v‖ + ‖v-w‖ * ‖w‖ := by
  have e : ⟪v,M v⟫_ℂ - ⟪w,M w⟫_ℂ = ⟪v-w,M v⟫_ℂ + ⟪w,M (v-w)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right,sub_add_sub_cancel]
  have h (x : Hilbert) : ‖M x‖ ≤ ‖x‖ := by simpa only [one_mul] using M.le_of_opNorm_le hc x
  rw [ev_eq,ev_eq,← Complex.sub_re,e]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  · rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

theorem ev_mul (z : ℂ) (x : Hilbert) (M : End) :
    ev (z • x) M = ‖z‖^2 * ev x M := by
  rw [ev_eq,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,mul_comm (conj z),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,ev_eq]

namespace Instrument
variable {P : Instrument ι}

theorem Close.sum_error (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (g : ι → ℝ)
    (hg : ∀ i, |g i| ≤ ‖P.op i x - P.amp i • x‖ * ‖P.op i x‖ +
       ‖P.op i x - P.amp i • x‖ * ‖P.amp i • x‖) :
    ∑ i, |g i| ≤ 2*a := by
  let d := fun i => ‖P.op i x - P.amp i • x‖
  have h₁ : ∑ i, d i * ‖P.op i x‖ ≤ a*1 :=
    cs ha zero_le_one hp (by rw [P.norm_sum,hx])
  have h₂ : ∑ i, d i * ‖P.amp i • x‖ ≤ a*1 :=
    cs ha zero_le_one hp (by simp only [norm_smul,hx,mul_one,P.unit,one_pow,le_refl])
  refine (sum_le_sum fun i _ => hg i).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- L¹ difference, twice the total variation distance. -/
theorem Close.variation (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1) :
    ∑ i, |P.prob x i - P.ideal i| ≤ 2*a := by
  apply hp.sum_error ha hx
  intro i
  have he : P.prob x i - P.ideal i = (‖P.op i x‖ - ‖P.amp i • x‖) *
      (‖P.op i x‖ + ‖P.amp i • x‖) := by
    rw [prob,ideal,norm_smul,hx,mul_one]
    ring
  rw [he,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),← mul_add]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

theorem Close.event (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (S : Finset ι) :
    |∑ i ∈ S, P.prob x i - ∑ i ∈ S, P.ideal i| ≤ 2*a := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun _ _ _ => abs_nonneg _).trans (hp.variation ha hx))

theorem Close.observed (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (B : ι → End) (hb : ∀ i, ‖B i‖ ≤ 1) :
    ∑ i, |ev (P.op i x) (B i) - P.ideal i * ev x (B i)| ≤ 2*a := by
  apply hp.sum_error ha hx
  intro i
  rw [ideal,← ev_mul]
  exact ev_diff (hb i) _ _

/-- Disturbance after forgetting the record, uniform over bounded tests. -/
theorem Close.nonselective (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (hm : ‖M‖ ≤ 1) : |∑ i, ev (P.op i x) M - ev x M| ≤ 2*a := by
  have he : ∑ i, P.ideal i * ev x M = ev x M := by
    rw [← sum_mul,show ∑ i, P.ideal i = 1 from P.unit,one_mul]
  have h := hp.observed ha hx (fun _ => M) (fun _ => hm)
  have hs := (abs_sum_le_sum_abs _ _).trans h
  rwa [sum_sub_distrib,he] at hs

/-- For a selected record event the unnormalized error is controlled.
Dividing by the observed probability is justified only when it is positive. -/
theorem Close.selected (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (hm : ‖M‖ ≤ 1) (S : Finset ι) :
    |∑ i ∈ S, ev (P.op i x) M - (∑ i ∈ S, P.prob x i) * ev x M| ≤ 4*a := by
  have ho := hp.observed ha hx (fun _ => M) (fun _ => hm)
  have h : |∑ i ∈ S, (ev (P.op i x) M - P.ideal i * ev x M)| ≤ 2*a :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun _ _ _ => abs_nonneg _).trans ho)
  rw [sum_sub_distrib,← sum_mul] at h
  have h1 : |ev x M| ≤ 1 := by simpa only [hx,one_pow] using Sample.ev_le hm x
  refine (abs_sub_le _ ((∑ i ∈ S, P.ideal i) * ev x M) _).trans ?_
  rw [← sub_mul,abs_mul,abs_sub_comm (∑ i ∈ S, P.ideal i)]
  exact (add_le_add h ((mul_le_of_le_one_right (abs_nonneg _) h1).trans
    (hp.event ha hx S))).trans_eq (by ring)

theorem Close.conditional (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (hm : ‖M‖ ≤ 1) (S : Finset ι) (hS : 0 < ∑ i ∈ S, P.prob x i) :
    |(∑ i ∈ S, ev (P.op i x) M)/(∑ i ∈ S, P.prob x i) - ev x M| ≤
      4*a/(∑ i ∈ S, P.prob x i) := by
  rw [div_sub' hS.ne',abs_div,abs_of_pos hS]
  exact div_le_div_of_nonneg_right (hp.selected ha hx hm S) hS.le

def post (P : Instrument ι) (x : Hilbert) (i : ι) :=
  ((‖P.op i x‖:ℂ))⁻¹ • P.op i x

theorem post_norm (i : ι) (hi : 0 < P.prob x i) : ‖P.post x i‖ = 1 := by
  have h : ‖P.op i x‖ ≠ 0 := fun hz => by simp [prob,hz] at hi
  rw [post,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ h]

theorem post_ev (P : Instrument ι) (x : Hilbert) (i : ι) (M : End) :
    ev (P.post x i) M = ev (P.op i x) M / P.prob x i := by
  rw [post,ev_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_pow,prob,div_eq_inv_mul]

theorem Close.post_bound (hp : P.Close x a) (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (hm : ‖M‖ ≤ 1) (i : ι) (hi : 0 < P.prob x i) :
    |ev (P.post x i) M - ev x M| ≤ 4*a / P.prob x i := by
  classical
  rw [post_ev]
  simpa only [sum_singleton] using hp.conditional ha hx hm {i} (by simpa only [sum_singleton])

#print axioms post_norm
#print axioms Close.post_bound
#print axioms Close.variation
#print axioms Close.observed
#print axioms Close.nonselective
#print axioms Close.conditional
end Instrument

end ADM.Quantum.Osgood.Pair.Sequence
