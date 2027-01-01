import SplitRaySteinhaus

/-! # A common null set for every candidate ray and every rephasing -/
noncomputable section
namespace ADM.Split.Oscillation
open SplitWick Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate Pointwise
open SplitWick.Recovery MeasureTheory Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {x y z : H}

variable {u : ℕ → ℝ → H} {δ : ℝ}

/-- At almost every time, each candidate ray loses at least a fixed
amount of probability along arbitrarily late indices. The exceptional set
is independent of the candidate. -/
theorem Fast.miss (h : Fast u δ) :
    ∀ᵐ t : ℝ, ∀ v : H, ‖v‖ = 1 → ∃ᶠ j in atTop, δ / 64 < loss v (u j t) := by
  filter_upwards [h.separated] with t ht v hv
  intro hf
  obtain ⟨k,hk⟩ := eventually_atTop.1 hf
  obtain ⟨j,hj,he⟩ := ht k
  have h₁ := not_lt.mp (hk k le_rfl)
  have h₂ := not_lt.mp (hk j hj)
  rw [symmetric] at h₁
  linarith only [h₁,h₂,he,triangle (h.unit k t) hv (h.unit j t)]

theorem Fast.no_ray (h : Fast u δ) :
    ∀ᵐ t : ℝ, ∀ v : H, ‖v‖ = 1 →
      ¬ Tendsto (fun j => ‖⟪v,u j t⟫_ℂ‖^2) atTop (𝓝 1) := by
  filter_upwards [h.miss] with t ht v hv hl
  have hh := hl.eventually (lt_mem_nhds (show 1 - δ / 64 < 1 by linarith [h.pos]))
  obtain ⟨_,hj,h'⟩ := ((ht v hv).and_eventually hh).exists
  exact (lt_sub_comm.mp hj).not_ge h'.le

theorem Fast.no_vector (h : Fast u δ) :
    ∀ᵐ t : ℝ, ∀ (c : ℕ → ℂ), (∀ᶠ j in atTop, ‖c j‖ = 1) →
      ∀ v : H, ¬ Tendsto (fun j => c j • u j t) atTop (𝓝 v) := by
  filter_upwards [h.no_ray] with t ht c hc v hv
  have hp : ‖v‖ = 1 := by
    refine tendsto_nhds_unique hv.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hc] with j hj
    simp only [norm_smul, hj, h.unit, mul_one]
  apply ht v hp
  have hq := ((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ) hv).norm.pow 2
  rw [inner_self_eq_norm_sq_to_K,hp,RCLike.ofReal_one,one_pow,norm_one,one_pow] at hq
  apply hq.congr'
  filter_upwards [hc] with j hj
  simp only [inner_smul_right,norm_mul,hj,one_mul]

#print axioms Fast.miss
#print axioms Fast.no_ray
#print axioms Fast.no_vector

end ADM.Split.Oscillation
