import GowdyOperatorFixed

/-!
# One dense projected coherent core for all accumulated observables
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

def avgLinear : Sector →ₗ[ℂ] fixed where
  toFun := projected
  map_add' x y := by
    apply Subtype.ext
    change average (x+y) = average x + average y
    simp only [average,map_add,intervalIntegral.integral_add
      ((shift_continuous x).intervalIntegrable _ _) ((shift_continuous y).intervalIntegrable _ _)]
  map_smul' c x := by
    apply Subtype.ext
    change average (c • x) = c • average x
    simp only [average,map_smul,intervalIntegral.integral_smul]

def avgMap : Sector →L[ℂ] fixed :=
  avgLinear.mkContinuous (2*Real.pi) (fun x => by
    change ‖∫ θ in (0:ℝ)..2*Real.pi, shift θ x‖ ≤ _
    rw [mul_comm (2*Real.pi)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2*Real.pi) (f := fun θ => shift θ x) (C := ‖x‖)
      (fun θ _ => (shift θ).norm_map x |>.le)
    simpa only [sub_zero,abs_of_pos (show 0 < 2*Real.pi by positivity)] using h)

def period : ℂ := ((2 * Real.pi : ℝ):ℂ)

theorem period_ne : period ≠ 0 := by
  unfold period
  exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)

theorem avg_fixed (x : fixed) : avgMap x.val = period • x := by
  apply Subtype.ext
  have h (θ : ℝ) := x.property θ
  change (∫ θ in (0:ℝ)..2*Real.pi, shift θ x.val) = period • x.val
  simp only [h,intervalIntegral.integral_const,sub_zero,period,Complex.coe_smul]

def test : Submodule ℂ fixed := Submodule.span ℂ (Set.range (fun w => avgMap (gen w)))

def packet (w : Modes) : test := ⟨avgMap (gen w),Submodule.subset_span ⟨w,rfl⟩⟩

theorem test_induction {P : test → Prop} (x : test)
    (h : ∀ w, P (packet w)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ (c : ℂ) x, P x → P (c • x)) : P x := by
  exact Submodule.span_induction (p := fun y hy => P ⟨y,hy⟩)
    (by rintro _ ⟨w,rfl⟩;exact h w) hz
    (fun a b h₁ h₂ => ha ⟨a,h₁⟩ ⟨b,h₂⟩) (fun c a h₁ => hs c ⟨a,h₁⟩) x.property

theorem test_vacuum : Physical.vacuum ∈ test := by
  have h : avgMap (gen rest) ∈ test := (packet rest).property
  rw [gen_rest,← vacuum_val,avg_fixed] at h
  simpa only [inv_smul_smul₀ period_ne] using test.smul_mem period⁻¹ h

theorem test_dense : Dense (test : Set fixed) := by
  intro x
  let K := test.topologicalClosure
  have h : avgMap x.val ∈ K := by
    refine gen_induction (P := fun y => avgMap y ∈ K) x.val
      (test.isClosed_topologicalClosure.preimage avgMap.continuous)
      (fun w => test.le_topologicalClosure (packet w).property) ?_ ?_ ?_
    · dsimp only; rw [map_zero]; exact K.zero_mem
    · intro a b p q
      rw [map_add]; exact K.add_mem p q
    · intro c a p
      rw [map_smul]; exact K.smul_mem c p
  rw [avg_fixed] at h
  change x ∈ K
  simpa only [inv_smul_smul₀ period_ne] using K.smul_mem period⁻¹ h

namespace Prescription

variable (A : Prescription)

theorem test_le : test ≤ A.physical.domain := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact A.projected_mem w

def evaluate : test →ₗ[ℂ] fixed := A.physical.toFun.comp (Submodule.inclusion A.test_le)

theorem evaluate_graph (x : test) : (x.val,A.evaluate x) ∈ A.physical.graph :=
  A.physical.mem_graph ⟨x.val,A.test_le x.property⟩

theorem evaluate_packet (w : Modes) : A.evaluate (packet w) = avgMap (A.act w) := by
  exact A.physical.mem_graph_snd_inj (A.evaluate_graph (packet w)) (A.projected_gen w) rfl

def restricted : LinearPMap ℂ (↥fixed) (↥fixed) := ⟨test,A.evaluate⟩

theorem projected_closure {x : Sector × Sector} (hx : x ∈ A.graph) :
    (avgMap x.1,avgMap x.2) ∈ A.restricted.graph.topologicalClosure := by
  let K := A.restricted.graph.topologicalClosure
  have hc : Continuous (fun y : Sector × Sector => (avgMap y.1,avgMap y.2)) :=
    (avgMap.continuous.comp continuous_fst).prodMk (avgMap.continuous.comp continuous_snd)
  refine A.graph_induction (P := fun y => (avgMap y.1,avgMap y.2) ∈ K) hx
    (A.restricted.graph.isClosed_topologicalClosure.preimage hc) (fun w => ?_)
    ?_ (fun a b p q => ?_) (fun c a p => ?_)
  · have h : ((packet w).val,A.evaluate (packet w)) ∈ A.restricted.graph :=
      A.restricted.mem_graph (packet w)
    rw [A.evaluate_packet] at h
    exact A.restricted.graph.le_topologicalClosure h
  · change (avgMap 0,avgMap 0) ∈ K
    rw [map_zero]; exact K.zero_mem
  · simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact K.add_mem p q
  · change (avgMap (c • a.1),avgMap (c • a.2)) ∈ K
    rw [map_smul,map_smul]; exact K.smul_mem c p

/-- In particular the physical restriction on the common finite test space
is closable, with the specified closed graph as its closure. -/
theorem restricted_closure : A.restricted.graph.topologicalClosure = A.physical.graph := by
  apply le_antisymm
  · refine closure_minimal ?_ A.physical_closed
    intro p hp
    obtain ⟨v,rfl⟩ := (A.restricted.mem_graph_iff').mp hp
    exact A.evaluate_graph v
  · intro x hx
    rw [A.physical_graph,A.mem_physicalGraph] at hx
    have h := A.projected_closure hx
    change (avgMap x.1.val,avgMap x.2.val) ∈ _ at h
    rw [avg_fixed,avg_fixed] at h
    change period • x ∈ _ at h
    simpa only [inv_smul_smul₀ period_ne] using
      A.restricted.graph.topologicalClosure.smul_mem period⁻¹ h

end Prescription

#print axioms avg_fixed
#print axioms test_induction
#print axioms test_vacuum
#print axioms test_dense
#print axioms Prescription.test_le
#print axioms Prescription.evaluate_graph
#print axioms Prescription.evaluate_packet
#print axioms Prescription.restricted_closure
end ADM.Gowdy.Operator
