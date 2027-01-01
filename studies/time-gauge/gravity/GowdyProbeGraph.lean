import GowdyProbeLocal

/-! # Number probes in the closed graph, simultaneously for all prescriptions -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


def localKet (i : ℕ) := slot (reference Position₂.h) i
def excited (i : ℕ) := fill (reference Position₂.h) i radial

theorem flip_vac (i : ℕ) : flipAt i vacuumKet = excitation i := by
  rw [←gen_rest,swap_gen rest i rfl]
  rfl

theorem ref_empty (i : ℕ) : fill (reference Position₂.h) i Position₂.h.val =
    reference Position₂.h := fill_self _ _

theorem local_norm (i : ℕ) (x : H₂) : ‖localKet i x‖ = ‖x‖ := by
  rw [localKet,slot_apply,norm_fill,ref_empty,reference_norm,one_mul]

theorem local_radial (i : ℕ) : localKet i radial = excitation i := (excite_ket i).symm

theorem local_inner (i : ℕ) (x : H₂) : ⟪excitation i,localKet i x⟫_ℂ = ⟪radial,x⟫_ℂ := by
  rw [excite_ket,localKet,slot_apply,inner_fill,ref_empty,
    inner_self_eq_norm_sq_to_K,reference_norm]
  simp

theorem local_adj (w : Modes) (f : Word Position₂.h) (j : ℕ) (u v : H₂)
    (h : ⟪coherent (w.val j),v⟫_ℂ = ⟪u,f.val j⟫_ℂ) :
    ⟪gen w,slot f j v⟫_ℂ = ⟪slot (pack w) j u,ket f⟫_ℂ := by
  have a := inner_fill (pack w) f j u (f.val j)
  rw [fill_self] at a
  rw [gen,slot_apply,slot_apply,inner_fill_right,a]
  exact congrArg (fun b => _ * b) h

theorem on_site (w : Modes) (i : ℕ) (F : Form) (c : ℝ) :
    ⟪gen w,localKet i (response F c)⟫_ℂ = ⟪localAct F c w i,excitation i⟫_ℂ := by
  have h : (excited i).val i = radial := by simp [excited,fill]
  have e : ∀ u, slot (excited i) i u = localKet i u := by
    intro u
    rw [localKet,slot_apply,slot_apply]
    apply congrArg ket
    apply Subtype.ext
    funext j
    by_cases hj : j = i <;> simp [excited,fill,hj]
  rw [←e,excite_ket]
  apply local_adj
  rw [h,response_symmetric]

theorem flip_slot (i j : ℕ) (hne : i ≠ j) (u : H₂) :
    flipAt i (localKet j u) = slot (excited i) j u := by
  rw [flipAt,localKet,slot_apply,site_ket,slot_apply]
  apply congrArg ket
  apply Subtype.ext
  funext n
  by_cases h : n = i
  · subst n
    simp only [change,fill,Finset.mem_singleton,if_neg hne,excited]
    exact swapPair_vacuum
  · simp [change,fill,h,excited]

theorem off_site (w : Modes) (i j : ℕ) (hne : i ≠ j) (F : Form) (c : ℝ) :
    ⟪gen w,flipAt i (localAct F c rest j)⟫_ℂ = ⟪localAct F c w j,excitation i⟫_ℂ := by
  have h : (excited i).val j = vacuum₂ := by
    simp only [excited,fill,if_neg hne.symm]
    rfl
  rw [localAct,pack_rest,←localKet,flip_slot i j hne,excite_ket]
  apply local_adj
  rw [h,←coherent_origin]
  exact siteEnergy_symmetric F c (w.val j) origin

variable (A : Prescription) (i : ℕ)

/-- Vacuum action of every other mode, resummed in norm. -/
def other := A.act rest - A.term rest i

theorem omit_limit (w : Modes) :
    Tendsto (fun n => ∑ j ∈ (Finset.range n).erase i, A.term w j) atTop
      (𝓝 (A.act w - A.term w i)) := by
  refine ((A.act_limit w).sub_const (A.term w i)).congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (sub_eq_iff_eq_add.mpr (Finset.sum_erase_add _ _ (Finset.mem_range.mpr hn)).symm)

theorem other_even : reflectAt i (other A i) = other A i := by
  have p := omit_limit A i rest
  apply tendsto_nhds_unique (((reflectAt i).continuous.tendsto _).comp p)
  refine p.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j hj =>
    (reflect_other rest i j rfl (Finset.mem_erase.mp hj).1.symm _).symm

theorem other_adj (w : Modes) :
    ⟪gen w,flipAt i (other A i)⟫_ℂ = ⟪A.act w - A.term w i,excitation i⟫_ℂ := by
  have p := ((flipAt i).continuous.tendsto _).comp (omit_limit A i rest)
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) ?_
  refine ((omit_limit A i w).inner (𝕜 := ℂ) tendsto_const_nhds).congr'
    (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [map_sum,inner_sum,sum_inner]
  exact Finset.sum_congr rfl fun j hj =>
    (off_site w i j (Finset.mem_erase.mp hj).1.symm (A.F j) (A.c j)).symm

def result := flipAt i (other A i) + localKet i (response (A.F i) (A.c i))

theorem result_graph : (excitation i,result A i) ∈ A.graph := by
  rw [full_graph_iff]
  intro w
  rw [result,inner_add_right,other_adj,on_site,inner_sub_left,Prescription.term,sub_add_cancel]

theorem result_fixed : result A i ∈ fixed := by
  intro δ
  have h := A.graph_rotate (angles δ) (result_graph A i)
  simp only [excitation_fixed] at h
  have e := A.graph_zero _ (A.graph.sub_mem h (result_graph A i)) (sub_self _)
  exact sub_eq_zero.mp e

def output : fixed := period⁻¹ • (⟨result A i,result_fixed A i⟩ : fixed)

theorem probe_graph : (physicalPair i,output A i) ∈ A.metricMean.graph := by
  rw [A.metric_graph]
  simp only [output,smul_inv_smul₀ period_ne]
  rw [A.physical_graph,A.mem_physicalGraph]
  exact result_graph A i

theorem common_domain : physicalPair i ∈ A.metricMean.domain := by
  obtain ⟨x,hx,_⟩ := A.metricMean.mem_graph_iff.mp (probe_graph A i)
  change x.val = physicalPair i at hx
  rw [←hx]
  exact x.property

#print axioms other_even
#print axioms result_graph
#print axioms probe_graph
#print axioms common_domain
end ADM.Gowdy.Operator.Probe
