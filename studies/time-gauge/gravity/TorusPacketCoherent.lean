import TorusPacketDominate

/-! # Infinite coherent states by finite-section Hilbert convergence -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Fixed

def energy (α : Labels) (S : Finset Site) := ∑ i : Mode S, ‖α (embed S i)‖^2

def sectionVector (α : Labels) (S : Finset Site) : Space :=
  Ray.insert S (coherent (α ∘ embed S))

theorem section_unit (α : Labels) (S : Finset Site) : ‖sectionVector α S‖ = 1 := by
  rw [sectionVector,LinearIsometry.norm_map,coherent_norm]

variable {α : Labels} {T : Finset Site}

theorem energy_limit (ha : SquareSummable α) :
    Tendsto (energy α) atTop (𝓝 (power α)) := by
  have h := (show HasSum (fun i => ‖α i‖^2) (power α) from ha.hasSum)
  have hs : Tendsto Active.modes atTop atTop := tendsto_atTop.mpr Active.covers
  exact (h.comp hs).congr fun S => by simp only [Function.comp_apply,Active.modes,Finset.sum_map,energy]

theorem energy_le (ha : SquareSummable α) (S : Finset Site) : energy α S ≤ power α := by
  have h := ha.sum_le_tsum (Active.modes S) (fun i _ => sq_nonneg _)
  simpa only [Active.modes,Finset.sum_map,energy] using h

theorem entry (α : Labels) (μ : Occ S) :
    ⟪basis AllMode (μ.map (embed S)),sectionVector α S⟫_ℂ =
      ↑(Real.exp (-energy α S / 2)) * coeff (μ.map (embed S)) α := by
  rw [sectionVector,Ray.insert_entry,coherent_apply,phi,coeff_embed,coeff_finite]
  rfl

theorem compare_entry (α : Labels) (μ : Occ S) (hst : S ⊆ T) :
    ⟪basis AllMode (μ.map (embed S)),sectionVector α T⟫_ℂ =
      ↑(Real.exp (-energy α T / 2)) * coeff (μ.map (embed S)) α := by
  have hm : (μ.map (TorusQuantum.modeIn hst)).map (embed T) = μ.map (embed S) := by
    simp only [Multiset.map_map,Function.comp_def,embed_grow]
  rw [← hm,entry]

theorem section_overlap (α : Labels) (hst : S ⊆ T) :
    ⟪sectionVector α S,sectionVector α T⟫_ℂ =
      ↑(Real.exp ((energy α S - energy α T)/2)) := by
  let A := (Ray.insert S).toContinuousLinearMap
  let x := coherent (α ∘ embed S)
  let c := (↑(Real.exp ((energy α S - energy α T)/2)) : ℂ)
  have he : A.adjoint (sectionVector α T) = c • x := by
    apply lp.ext
    funext μ
    rw [← basis_left,← basis_left,ContinuousLinearMap.adjoint_inner_right,inner_smul_right]
    change ⟪Ray.insert S (basis (Mode S) μ),sectionVector α T⟫_ℂ =
      c * ⟪basis (Mode S) μ,x⟫_ℂ
    rw [Ray.insert_basis,compare_entry _ _ hst,basis_left,← Ray.insert_entry x μ]
    change _ = c * ⟪basis AllMode (μ.map (embed S)),sectionVector α S⟫_ℂ
    rw [entry,← mul_assoc]
    unfold c
    rw [← Complex.ofReal_mul,← Real.exp_add]
    congr 3
    ring
  change ⟪A x,sectionVector α T⟫_ℂ = c
  rw [← ContinuousLinearMap.adjoint_inner_right,he,inner_smul_right,
    inner_self_eq_norm_sq_to_K,show ‖x‖ = 1 from coherent_norm _]
  simp

theorem cauchy (ha : SquareSummable α) : CauchySeq (sectionVector α) := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have he : Tendsto (fun S => (energy α S - power α)/2) atTop (𝓝 0) := by
    simpa only [sub_self,zero_div] using ((energy_limit ha).sub_const (power α)).div_const 2
  have ht := Real.tendsto_exp_nhds_zero_nhds_one.comp he
  have hg : 1 - ε^2/2 < 1 := by linarith [sq_pos_of_pos hε]
  obtain ⟨S,hS⟩ := (ht.eventually (lt_mem_nhds hg)).exists
  refine ⟨S,fun T hst => ?_⟩
  have hb : 1 - ε^2/2 < Real.exp ((energy α S - energy α T)/2) :=
    lt_of_lt_of_le hS (Real.exp_le_exp.mpr (by linarith [energy_le ha T]))
  rw [dist_comm,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [norm_sub_sq (𝕜:=ℂ),section_overlap _ hst,section_unit,section_unit]
  change (1:ℝ)^2 - 2 * (↑(Real.exp _) : ℂ).re + 1^2 < _
  rw [Complex.ofReal_re]
  linarith

/-- The coherent vector of the original, untruncated label. Its use requires
a proof of square summability in the chosen coordinates. -/
def vector (α : Labels) (_ : SquareSummable α) : Space :=
  limUnder atTop (sectionVector α)

theorem section_limit (ha : SquareSummable α) :
    Tendsto (sectionVector α) atTop (𝓝 (vector α ha)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy ha))

theorem unit (ha : SquareSummable α) : ‖vector α ha‖ = 1 :=
  tendsto_nhds_unique (section_limit ha).norm
    (tendsto_const_nhds.congr fun S => (section_unit α S).symm)

theorem vector_coeff (ha : SquareSummable α) (μ : AllOcc) :
    vector α ha μ = ↑(Real.exp (-power α/2)) * coeff μ α := by
  obtain ⟨S,hS⟩ := (Active.covers μ.toFinset).exists
  obtain ⟨ν,rfl⟩ := supported μ (embed S) fun i hi => by
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp (hS (Multiset.mem_toFinset.mpr hi))
    exact ⟨k,hk⟩
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (((energy_limit ha).neg.div_const 2).rexp)
  rw [← basis_left]
  apply tendsto_nhds_unique ((tendsto_const_nhds (x:=basis AllMode (ν.map (embed S)))).inner
    (𝕜:=ℂ) (section_limit ha))
  refine (h.mul_const _).congr' ?_
  filter_upwards [eventually_ge_atTop S] with T hst using (compare_entry α ν hst).symm

#print axioms vector_coeff
#print axioms section_limit
#print axioms unit

end Fixed

end ADM.Quantum.AntiWick.Infinite.Packet
