import TorusPacketObservables

/-! # Product-topology localization by approximation in every finite section -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Shear
open Filter Set
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

theorem exists_fits {α : Labels} {U : Set Labels} (hu : U ∈ 𝓝 α) :
    ∃ S : Finset Site, Fits (α ∘ embed S) U := by
  rw [nhds_pi] at hu
  obtain ⟨J, V, hv, hsub⟩ := Filter.mem_pi'.mp hu
  obtain ⟨R, hR⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  have step (i : AllMode) :
      ∀ᶠ n in atTop, ∀ y : Labels,
        ‖α ∘ embed (R n) - y ∘ embed (R n)‖ < tolerance n → y i ∈ V i := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hv i)
    filter_upwards [hR.eventually (eventually_seen i),
      tolerance_zero.eventually (gt_mem_nhds hε)] with n hk ht y hy
    obtain ⟨k, rfl⟩ := hk
    apply hb
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact ((pi_norm_lt_iff (tolerance_pos n)).mp hy k).trans ht
  obtain ⟨n, hn⟩ := ((eventually_all_finset J).mpr (fun i _ => step i)).exists
  exact ⟨R n, tolerance n, tolerance_pos n, fun y hy => hsub fun i hi => hn i hi y hy⟩

theorem compare (A : Space →L[ℂ] Space) (ha : ‖A‖ ≤ 1)
    {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪y, A y⟫_ℂ).re + 2 * ‖x - y‖ := by
  have pair (u v : Space) : (⟪u, A v⟫_ℂ).re ≤ ‖u‖ * ‖v‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((A.le_of_opNorm_le ha v).trans_eq (one_mul _))
      (norm_nonneg _)
  have h₁ := pair (x - y) x
  have h₂ := pair y (x - y)
  rw [inner_sub_left, Complex.sub_re, hx, mul_one] at h₁
  rw [map_sub, inner_sub_right, Complex.sub_re, hy, one_mul] at h₂
  linarith only [h₁, h₂]

variable {S : Finset Site} {η : ℝ} {U : Set Labels}

/-- No rationality or projection penalty is required for the unprojected source. -/
theorem source_control {z : Mode S → ℂ} (hu : Fits z U) (hη : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (f : Labels → ℝ) (hf : Measurable f)
      (hb : ∀ y, |f y| ≤ 1), (∀ y, Real.sqrt h • y ∈ U → f y = 0) →
      (⟪source z h, operator f hf hb (source z h)⟫_ℂ).re ≤ η := by
  obtain ⟨δ, hδ, hu'⟩ := hu
  have ht := (tail_decay S hδ).comp (rounds_tend (q := 1) (by decide))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hη)]
    with h hh he f hf hb he'
  let r := δ * Real.sqrt (rounds 1 h : ℝ)
  have hp : 1 ≤ Ray.penalty S (rounds 1 h) := by
    apply one_le_pow₀
    linarith [Nat.cast_nonneg (α := ℝ) (rounds 1 h)]
  have hn : 0 ≤ tail (S := S) 0 r := by
    apply MeasureTheory.integral_nonneg
    intro x
    exact mul_nonneg (by unfold far; split <;> norm_num) (Real.exp_pos _).le
  refine le_trans ?_ ((le_mul_of_one_le_left hn hp).trans (le_of_lt he))
  rw [tail_translate _ (center z h), tail, ← Ray.insert_diagonal _ (far_measurable _ _)
    (far_bound _ _)]
  exact operator_mono _ _ _ _ _ (dominates hδ hu' hh (by decide : 0 < 1) hb he') (source z h)

/-- The state is fixed before selecting the section. This suffices even for
tests depending on infinitely many coordinates. -/
theorem localized_of_close {α : Labels} {ψ : ℝ → ↥neutral}
    (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hc : ∀ S : Finset Site,
      Tendsto (fun h => ‖(ψ h).val - source (α ∘ embed S) h‖) (𝓝[>] 0) (𝓝 0)) :
    Localized α ψ := by
  refine ⟨hu, ?_⟩
  intro U hU η hη
  obtain ⟨S, hs⟩ := exists_fits hU
  filter_upwards [self_mem_nhdsWithin, source_control hs (half_pos hη),
    (hc S).eventually (gt_mem_nhds (show 0 < η / 4 by positivity))]
    with h hh he hd f hf hb _ _ hmiss
  have hu' : ‖(ψ h).val‖ = 1 := hu h hh
  refine (compare _ (operator_norm f hf hb) hu' (source_unit (α ∘ embed S) h)).trans ?_
  linarith only [he f hf hb hmiss, show ‖(ψ h).val - source (α ∘ embed S) h‖ < η / 4 from hd]

#print axioms exists_fits
#print axioms localized_of_close
end ADM.Quantum.AntiWick.Infinite.Packet.Shear
