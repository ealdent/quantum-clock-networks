import SliceHorizonProbability

/-! # Scalar response bounds on the calibrated interval -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
theorem cos_bound (t r : ℝ) : |Real.cos t - Real.cos r| ≤ |t - r| := by
  have hd (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) : ‖deriv Real.cos x‖ ≤ 1 := by
    rw [(Real.hasDerivAt_cos x).deriv,Real.norm_eq_abs,abs_neg]
    exact Real.abs_sin_le_one x
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_cos x).differentiableAt) hd (mem_univ r) (mem_univ t)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem sin_bound (t r : ℝ) : |Real.sin t - Real.sin r| ≤ |t - r| := by
  have hd (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) : ‖deriv Real.sin x‖ ≤ 1 := by
    rw [(Real.hasDerivAt_sin x).deriv,Real.norm_eq_abs]
    exact Real.abs_cos_le_one x
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_sin x).differentiableAt) hd (mem_univ r) (mem_univ t)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem avg_nonnegative (f : R) (hf : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_cases he : ∃ x, 0 < eval x f
  · obtain ⟨x,hx⟩ := he
    exact (avg_pos_of_point _ hf _ hx).le
  push_neg at he
  have h0 : f = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (he x) (hf x)
  rw [h0,map_zero]

theorem avg_mono {f g : R} (h : ∀ x, eval x f ≤ eval x g) : avg f ≤ avg g := by
  have hl := avg_nonnegative (g-f) (fun x => by rw [map_sub]; exact sub_nonneg.mpr (h x))
  rwa [map_sub,sub_nonneg] at hl

theorem avg_bound {f : R} (h : ∀ x, |eval x f| ≤ ε) : |avg f| ≤ ε := by
  have ha := avg_mono (f:=f) (g:=ε • (1:R)) (fun x => by
    rw [map_smul,map_one,smul_eq_mul,mul_one]; exact (abs_le.mp (h x)).2)
  have hb := avg_mono (f:=(-ε) • (1:R)) (g:=f) (fun x => by
    rw [map_smul,map_one,smul_eq_mul,mul_one]; exact (abs_le.mp (h x)).1)
  simp only [map_smul,avg_one,smul_eq_mul,mul_one] at ha hb
  exact abs_le.mpr ⟨hb,ha⟩

theorem sin_margin (h : z ≤ y) (hc : ∀ t ∈ Icc z y, 1/2 ≤ Real.cos t) :
    (y-z)/2 ≤ Real.sin y - Real.sin z := by
  rcases h.eq_or_lt with rfl|hl
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hl
    Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
  have hb := hc t (Ioo_subset_Icc_self ht)
  rw [he,le_div_iff₀ (sub_pos.mpr hl)] at hb
  linarith

theorem sin_small_margin (h : z ≤ y) (hz : |z| ≤ 1) (hy : |y| ≤ 1) :
    (y-z)/2 ≤ Real.sin y - Real.sin z := by
  refine sin_margin h (fun t ht => ?_)
  have ha := (abs_le.mp hz).1.trans ht.1
  have hb := ht.2.trans (abs_le.mp hy).2
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=t)]
#print axioms cos_bound
#print axioms sin_bound
#print axioms avg_nonnegative
#print axioms avg_mono
#print axioms avg_bound
#print axioms sin_margin
#print axioms sin_small_margin

end ADM.Slice.GraphFlux.ProperNormal.Horizon
