import GowdySingleMean

/-! # The ideal launch belongs to the common mean-geometry domain -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum
open Beam (circumference)

def oneTurn (i : ℕ) (θ : ℝ) (j : ℕ) := if j = i then θ else 0

theorem oneTurn_cont (i : ℕ) : Continuous (oneTurn i) := by
  apply continuous_pi
  intro j
  by_cases hij : j = i
  · simpa only [oneTurn,if_pos hij] using (continuous_id (X:=ℝ))
  simpa only [oneTurn,if_neg hij] using (continuous_const (X:=ℝ) (y:=(0:ℝ)))

theorem turn_slot (f : Word Position₂.h) (i : ℕ) (z : H₂) (θ : ℝ) :
    rotate (oneTurn i θ) (slot f i z) = slot f i (R θ z) := by
  rw [slot_apply,rotate_ket,slot_apply]
  apply congrArg ket
  apply Subtype.ext
  funext j
  by_cases hij : j = i <;> simp [Position₂.rotated,fill,oneTurn,hij,R_zero]

/-- Average in a single circle while preserving the closed full graph. -/
theorem average_mem (A : Prescription) (i : ℕ) {x : Sector} (hx : x ∈ A.full.domain) :
    (∫ θ in (0:ℝ)..circumference, rotate (oneTurn i θ) x) ∈ A.full.domain := by
  obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp hx
  rw [A.full_graph] at hy
  let G := A.graph
  letI : CompleteSpace G := A.graph_closed.completeSpace_coe
  let f : ℝ → G := fun θ => ⟨(rotate (oneTurn i θ) x,rotate (oneTurn i θ) y),
    A.graph_rotate (x:=(x,y)) (oneTurn i θ) hy⟩
  have hf : Continuous f := (((rotate_continuous x).comp (oneTurn_cont i)).prodMk
    ((rotate_continuous y).comp (oneTurn_cont i))).subtype_mk _
  let z := ∫ θ in (0:ℝ)..circumference, f θ
  let L := (ContinuousLinearMap.fst ℂ Sector Sector).comp G.subtypeL
  have he : z.val.1 = ∫ θ in (0:ℝ)..circumference, rotate (oneTurn i θ) x :=
    (L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm
  rw [←he,LinearPMap.mem_domain_iff]
  exact ⟨z.val.2,by rw [A.full_graph]; exact z.property⟩

theorem ring_mem (A : Prescription) (i : ℕ) (r : ℝ) (f : Word Position₂.h)
    (h : slot f i (coherent (axis r)) ∈ A.full.domain) :
    slot f i (ringState r) ∈ A.full.domain := by
  have he := average_mem A i h
  simp only [turn_slot] at he
  rw [ringState,←Complex.coe_smul,map_smul]
  apply Submodule.smul_mem
  rw [radial,←(slot f i).intervalIntegral_comp_comm ((orbit_cont r).intervalIntegrable _ _)]
  exact he

theorem rings_domain (A : Prescription) (S : Finset ℕ) (r : ℝ) (f : Word Position₂.h)
    (hs : ∀ i ∈ S, f.val i = ringState r) (ht : ∀ i ∉ S, ∃ z, f.val i = coherent z) :
    ket f ∈ A.full.domain := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    choose z hz using fun i => ht i (Finset.notMem_empty _)
    let w : Modes := ⟨fun i => if i < level f then z i else origin,
      level f,fun i hi => if_neg (not_lt.mpr hi)⟩
    have e : f = pack w := by
      apply Subtype.ext
      funext i
      change f.val i = coherent (if i < level f then z i else origin)
      split_ifs with hi
      · exact hz i
      rw [after_level f i (le_of_not_gt hi),coherent_origin]
      rfl
    rw [e,LinearPMap.mem_domain_iff]
    exact ⟨A.act w,by rw [A.full_graph]; exact A.graph_gen w⟩
  | @insert i S hi ih =>
    rw [←slot_self f i,hs i (Finset.mem_insert_self ..)]
    apply ring_mem
    rw [slot_apply]
    refine ih _ ?_ ?_
    · intro j hj
      have h : j ≠ i := fun e => hi (e ▸ hj)
      simpa only [fill,if_neg h] using hs j (Finset.mem_insert_of_mem hj)
    intro j hj
    by_cases h : j = i
    · exact ⟨axis r,by simp [fill,h]⟩
    simpa only [fill,if_neg h] using ht j (by simp [h,hj])

theorem physical_mem (A : Prescription) (x : fixed) (hx : x.val ∈ A.full.domain) :
    x ∈ A.metricMean.domain := by
  obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp hx
  rw [A.full_graph] at hy
  have h : y ∈ fixed := by
    intro θ
    have hz := A.graph_rotate (x:=(x.val,y)) (angles θ) hy
    apply sub_eq_zero.mp
    exact A.graph_zero _ (A.graph.sub_mem hz hy) (sub_eq_zero.mpr (x.property θ))
  change x ∈ A.physical.domain
  exact LinearPMap.mem_domain_iff.mpr ⟨⟨y,h⟩,by rw [A.physical_graph,A.mem_physicalGraph]; exact hy⟩

theorem prepared_domain (A : Prescription) (S : Finset ℕ) (r : ℝ) :
    prepared S r ∈ A.metricMean.domain := by
  apply physical_mem
  exact rings_domain A S r (rings S r) (fun _ hi => active hi r)
    (fun _ hi => ⟨origin,(inactive hi r).trans coherent_origin.symm⟩)

#print axioms prepared_domain

end ADM.Gowdy.Single
