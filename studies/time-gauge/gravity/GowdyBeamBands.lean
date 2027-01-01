import GowdyBeamMask

/-! # Joint diagonalization for arbitrary angular-frequency masks -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical

variable {B : Prescription} (H : Strict B) (S : Set ℕ)

include H

theorem selected_move (w z : Modes) :
    ⟪(select B S).act w,H.changeBasis (gen z)⟫_ℂ =
      ⟪gen w,H.changeBasis ((select H.normal S).act z)⟫_ℂ := by
  have hw := ((select B S).act_limit w).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := H.changeBasis (gen z)))
  have hz := (tendsto_const_nhds (x := gen w)).inner (𝕜 := ℂ)
    (H.changeBasis.continuous.continuousAt.tendsto.comp ((select H.normal S).act_limit z))
  refine tendsto_nhds_unique (hw.congr' (Eventually.of_forall fun n => ?_)) hz
  simp only [Function.comp_apply,map_sum,sum_inner,inner_sum,select_term]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi,if_true,H.term_move]
  simp [hi]

theorem selected_pull (w : Modes) :
    (H.changeBasis.symm (gen w),H.changeBasis.symm ((select B S).act w)) ∈
      (select H.normal S).graph := by
  rw [full_graph_iff]
  intro z
  rw [← H.changeBasis.inner_map_map (gen z),← H.changeBasis.inner_map_map ((select H.normal S).act z),
    H.changeBasis.apply_symm_apply,H.changeBasis.apply_symm_apply]
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg conj (selected_move H S w z)).trans (inner_conj_symm _ _))

theorem selected_lift (x y : Sector) (e : (x,y) ∈ (select H.normal S).graph) :
    (H.changeBasis x,H.changeBasis y) ∈ (select B S).graph := by
  rw [full_graph_iff]
  intro w
  rw [← H.changeBasis.symm.inner_map_map (gen w),← H.changeBasis.symm.inner_map_map
    ((select B S).act w),H.changeBasis.symm_apply_apply,H.changeBasis.symm_apply_apply]
  exact (select H.normal S).graph_sym (selected_pull H S w) e

def perMode (B : Prescription) (z : Pattern) (i : ℕ) :=
  Circular.energy (B.F i) (B.c i) (z i)

def bandSum (B : Prescription) (S : Set ℕ) (z : Pattern) :=
  ∑' i, S.indicator (perMode B z) i

def value (B : Prescription) (S : Set ℕ) (z : Balanced) :=
  bandSum B S z.val / Back.period

theorem band_hasSum (z : Pattern) :
    HasSum (S.indicator (perMode B z)) (bandSum B S z) :=
  (Summable.indicator (H.energy_sum z).summable S).hasSum

theorem selected_full_graph (z : Pattern) :
    (Occupation.vector z,(bandSum B S z:ℂ) • Occupation.vector z) ∈
      (select H.normal S).graph := by
  rw [full_graph_iff]
  intro w
  rw [inner_smul_right]
  have he := ((band_hasSum H S z).mapL Complex.ofRealCLM).tendsto_sum_nat.mul_const
    ⟪gen w,Occupation.vector z⟫_ℂ
  have ht := ((select H.normal S).act_limit w).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := Occupation.vector z))
  refine tendsto_nhds_unique he (ht.congr' ?_)
  filter_upwards with n
  simp only [sum_inner,select_term,Finset.sum_mul,Complex.ofRealCLM_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi,if_true,H.occupation_term,Set.indicator_of_mem,perMode]
  simp [hi]

theorem selected_eigen (z : Balanced) :
    (H.eigenbasis z,(value B S z:ℂ) • H.eigenbasis z) ∈ (select B S).metricMean.graph := by
  rw [H.eigenbasis_apply,Prescription.metric_graph,Prescription.physical_graph,
    Prescription.mem_physicalGraph]
  have ep : period * (value B S z:ℂ) = (bandSum B S z.val:ℂ) := by
    rw [value,Complex.ofReal_div,←period_eq,mul_div_cancel₀ _ period_ne]
  change (H.changeBasis (Occupation.vector z.val),
    period • ((value B S z:ℂ) • H.changeBasis (Occupation.vector z.val))) ∈ _
  rw [smul_smul,ep,← map_smul]
  exact selected_lift H S _ _ (selected_full_graph H S z.val)

theorem selected_diagonal : Diagonal (select B S).metricMean H.eigenbasis (value B S) :=
  ⟨(select B S).metric_closed,fun x y => ((select B S).metric_symmetric x y).symm,
    selected_eigen H S⟩

theorem all_value (z : Balanced) : value B Set.univ z = eigenvalue B z := by
  rw [value,eigenvalue]
  congr 1
  exact (band_hasSum H Set.univ z.val).unique (by
    simpa only [Set.indicator_univ,perMode] using H.energy_sum z.val)

#print axioms selected_diagonal
#print axioms all_value

end ADM.Gowdy.Beam
