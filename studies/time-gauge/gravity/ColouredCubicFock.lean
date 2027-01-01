import ColouredCubicGram

/-! # Necessary and sufficient Fock realizability of a symmetric kernel

The norm is that of HalfFock.Space itself. In particular a divergent
coefficient assignment is impossible even for vectors outside the
three-particle subspace. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


def Represents (A : Pair → ℂ) (ψ : Space) : Prop :=
  ∀ p, ⟪ket p,ψ⟫_ℂ = 6*A p

theorem partial_inner {A : Pair → ℂ} {n : ℕ} {ψ : Space}
    (he : ∀ p ∈ band n, ⟪ket p,ψ⟫_ℂ = 6*A p) :
    ⟪partialWave A n,ψ⟫_ℂ = ((6 * ∑ p ∈ band n, ‖A p‖^2 : ℝ) : ℂ) := by
  rw [partialWave,sum_inner,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [inner_smul_left,he p hp,mul_left_comm,Complex.conj_mul']
  push_cast
  rfl

theorem partial_overlap {A : Pair → ℂ} (ha : Bose A) {n m : ℕ} (h : n ≤ m) :
    ⟪partialWave A n,partialWave A m⟫_ℂ =
      ((6 * ∑ p ∈ band n, ‖A p‖^2 : ℝ) : ℂ) :=
  partial_inner fun p hp => by
    rw [partialWave_read ha,if_pos (((mem_band _ _).mp hp).trans h)]

theorem partial_norm {A : Pair → ℂ} (ha : Bose A) (n : ℕ) :
    ‖partialWave A n‖^2 = 6 * ∑ p ∈ band n, ‖A p‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),partial_overlap ha le_rfl,
    RCLike.re_to_complex,Complex.ofReal_re]

theorem partial_dist {A : Pair → ℂ} (ha : Bose A) {n m : ℕ} (h : n ≤ m) :
    dist (partialWave A m) (partialWave A n) ^ 2 =
      ‖partialWave A m‖^2 - ‖partialWave A n‖^2 := by
  rw [dist_comm,dist_eq_norm,norm_sub_sq (𝕜:=ℂ),partial_overlap ha h,
    RCLike.re_to_complex,Complex.ofReal_re,partial_norm ha n]
  ring

/-- Exact interpolation of the finitely many coefficients costs at least
the squared norm of the corresponding partial wave. -/
theorem finite_floor {A : Pair → ℂ} (ha : Bose A) {n : ℕ} {ψ : Space}
    (he : ∀ p ∈ band n, ⟪ket p,ψ⟫_ℂ = 6*A p) : ‖partialWave A n‖^2 ≤ ‖ψ‖^2 := by
  have h := sq_nonneg ‖partialWave A n - ψ‖
  rw [norm_sub_sq (𝕜:=ℂ),partial_inner he,RCLike.re_to_complex,Complex.ofReal_re,
    partial_norm ha] at h
  rw [partial_norm ha]
  linarith

theorem Represents.summable {A : Pair → ℂ} {ψ : Space} (h : Represents A ψ)
    (ha : Bose A) : Summable (fun p => ‖A p‖^2) := by
  refine summable_of_sum_le (c:=‖ψ‖^2/6) (fun _ => sq_nonneg _) fun s => ?_
  obtain ⟨n,hn⟩ := (band_tendsto.eventually (eventually_ge_atTop s)).exists
  have e := finite_floor (n:=n) ha (fun p _ => h p)
  rw [partial_norm ha] at e
  exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => sq_nonneg _)).trans
    (by linarith)

theorem wave_limit {A : Pair → ℂ} (ha : Bose A) (hs : Summable (fun p => ‖A p‖^2)) :
    ∃ ψ : Space, Tendsto (partialWave A) atTop (𝓝 ψ) ∧ Represents A ψ ∧
      ‖ψ‖^2 = 6 * ∑' p, ‖A p‖^2 := by
  have hlim : Tendsto (fun n => ‖partialWave A n‖^2) atTop (𝓝 (6 * ∑' p, ‖A p‖^2)) := by
    simp only [partial_norm ha]
    exact (hs.hasSum.comp band_tendsto).const_mul 6
  have hc : CauchySeq (partialWave A) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (ε^2) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have b := hN n hn
    rw [Real.dist_eq] at b
    have e := (le_abs_self _).trans_lt b
    rw [←partial_dist ha hn] at e
    nlinarith [dist_nonneg (x:=partialWave A n) (y:=partialWave A N)]
  obtain ⟨ψ,hψ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ψ,hψ,fun p => ?_,tendsto_nhds_unique (hψ.norm.pow 2) hlim⟩
  apply tendsto_nhds_unique
    ((tendsto_const_nhds (x:=ket p)).inner (𝕜:=ℂ) hψ)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (shell p)] with n hn
  rw [partialWave_read ha,if_pos hn]

theorem vector_iff {A : Pair → ℂ} (ha : Bose A) :
    (∃ ψ : Space, Represents A ψ) ↔ Summable (fun p => ‖A p‖^2) := by
  refine ⟨fun ⟨_,h⟩ => h.summable ha,fun hs => ?_⟩
  obtain ⟨ψ,_,h,_⟩ := wave_limit ha hs
  exact ⟨ψ,h⟩

#print axioms partial_norm
#print axioms finite_floor
#print axioms Represents.summable
#print axioms wave_limit
#print axioms vector_iff
end ADM.Quantum.HalfFock.ColouredCubic
