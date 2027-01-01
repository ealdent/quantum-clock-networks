import GravInsertionCap
import GravInsertionJoint

/-! # Strong simultaneous approximation on all test representatives -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable {ι : Type*}
variable (u : Interaction) (r : Critical u)

def Strong (l : Filter ι) (c : ι → Test u) (V : Bivariate → Space) : Prop :=
  ∀ p : Test u, Tendsto (fun i => packet u r (multiply u (c i) p)) l
    (𝓝 (V (universal u r p)))

theorem Strong.incoming {l : Filter ι} {c : ι → Test u} {V : Bivariate → Space}
    (h : Strong u r l c V) : Incoming u r l c V := fun p => Weak.strong (h p)

theorem capped_iff (V : Bivariate → Space) (B : ℝ) :
    (∃ c : ℕ → Test u, Strong u r atTop c V ∧ ∀ i, budget u r (c i) ≤ B) ↔
    Diagonal V ∧ ‖V 1‖^2 ≤ B := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact (hc.incoming u r).cap (Eventually.of_forall h |>.frequently)
  rintro ⟨h,hB⟩
  obtain ⟨p,n,_,hc,hp,_⟩ := h.capped u r
  exact ⟨fun i => empirical u (n i) (p i),hp,fun i => (hc i).trans hB⟩

theorem multiply_comm (b p : Test u) :
    multiply u b p = multiply u p b := by
  apply Weight.OrderTest.ext
  intro z
  change b.val.val z * p.val.val z = p.val.val z * b.val.val z
  exact mul_comm _ _

def actionColumns : Test u →ₗ[ℂ] (Test u → Space) :=
  LinearMap.pi fun p => (packet u r).comp (multiply u p)

theorem actionColumns_apply (b p : Test u) :
    actionColumns u r b p = packet u r (multiply u b p) := by
  rw [multiply_comm]
  rfl

def reachable : Submodule ℂ (Test u → Space) :=
  (LinearMap.range (actionColumns u r)).topologicalClosure

def Realizable (V : Bivariate → Space) :=
  (fun p => V (universal u r p)) ∈ reachable u r

theorem strong_iff (V : Bivariate → Space) :
    Realizable u r V ↔ ∃ l : Filter (Test u), l.NeBot ∧ Strong u r l id V := by
  let F := actionColumns u r
  let x := fun p => V (universal u r p)
  have he : Realizable u r V ↔ x ∈ closure (Set.range F) := by
    rw [Realizable,reachable,← SetLike.mem_coe,Submodule.topologicalClosure_coe]
    rfl
  rw [he]
  constructor
  · intro h
    refine ⟨comap F (𝓝 x),comap_neBot_iff_frequently.mpr
      (mem_closure_iff_frequently.mp h),fun p => ?_⟩
    have t : Tendsto F (comap F (𝓝 x)) (𝓝 x) := tendsto_comap
    simpa only [F,actionColumns_apply,id_eq] using tendsto_pi_nhds.mp t p
  rintro ⟨l,hl,h⟩
  have t : Tendsto F l (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    simpa only [F,actionColumns_apply,id_eq] using h p
  exact mem_closure_of_tendsto t (Eventually.of_forall fun b => Set.mem_range_self b)

theorem Strong.realizable {l : Filter ι} [l.NeBot] {c : ι → Test u}
    {V : Bivariate → Space} (h : Strong u r l c V) : Realizable u r V := by
  rw [Realizable,reachable,← SetLike.mem_coe,Submodule.topologicalClosure_coe]
  have t : Tendsto (fun i => actionColumns u r (c i)) l
      (𝓝 (fun p => V (universal u r p))) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    simp only [actionColumns_apply]
    exact h p
  exact mem_closure_of_tendsto t (Eventually.of_forall fun i =>
    LinearMap.mem_range_self _ (c i))

theorem realize_limit {l : Filter ι} [l.NeBot] (V : Bivariate → Space)
    (A : ι → Bivariate → Space) (ha : ∀ i, Realizable u r (A i))
    (ht : ∀ p, Tendsto (fun i => A i p) l (𝓝 (V p))) : Realizable u r V := by
  have t : Tendsto (fun i p => A i (universal u r p)) l (𝓝 (fun p => V (universal u r p))) :=
    tendsto_pi_nhds.mpr fun p => ht _
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto t (Eventually.of_forall ha)

#print axioms capped_iff
#print axioms strong_iff
#print axioms Strong.realizable
#print axioms realize_limit
end ADM.Quantum.GravJoint.Local
