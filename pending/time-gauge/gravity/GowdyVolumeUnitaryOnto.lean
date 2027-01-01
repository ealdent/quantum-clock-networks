import GowdyVolumeUnitaryData

/-! # A sharp criterion for having both components unrestricted -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

/-- The adjoint kernel is the missing part of the second component. -/
theorem dense_iff (b : ℝ) :
    DenseRange (G.B b) ↔ ∀ v, ContinuousLinearMap.adjoint (G.B b) v = 0 → v = 0 := by
  constructor
  · intro hd v hv
    have h : ⟪v,v⟫_ℂ = 0 := hd.induction_on (p := fun w => ⟪v,w⟫_ℂ = 0) v
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) (fun w => by
        change ⟪v,G.B b w⟫_ℂ = 0
        rw [← ContinuousLinearMap.adjoint_inner_left,hv,inner_zero_left])
    exact inner_self_eq_zero.mp h
  · intro hi v
    let S := LinearMap.range (G.B b).toLinearMap
    change v ∈ S.topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro y hy
    have hv : ContinuousLinearMap.adjoint (G.B b) y = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy _ ⟨_,rfl⟩)
    rw [hi y hv,inner_zero_left]

theorem onto (c : ℝ) (hG : ∀ᵐ b : ℝ, DenseRange (G.B b)) :
    Function.Surjective (chart G c) := by
  intro y
  rw [range_iff]
  filter_upwards [hG] with b hb
  exact hb _

open TopologicalSpace (denseSeq denseRange_denseSeq)

theorem onto_iff [TopologicalSpace.SeparableSpace F] (c : ℝ) :
    Function.Surjective (chart G c) ↔ ∀ᵐ b : ℝ, DenseRange (G.B b) := by
  refine ⟨fun h => ?_,onto G c⟩
  have hh : ∀ᵐ b : ℝ, ∀ n i : ℕ, b ∈ Icc (-(n : ℝ)) n →
      denseSeq F i ∈ closure (Set.range (G.B b)) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ?_
    let v : Fibre E F := WithLp.toLp 2 (0,denseSeq F i)
    let y : Kin (Fibre E F) := indicatorConstLp 2 measurableSet_Icc (band_finite n) v
    filter_upwards [(range_iff G c y).mp (h y),indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Icc) (hμs := band_finite n) (c := v)] with b hb he hm
    change y b = _ at he
    rw [he,indicator_of_mem hm] at hb
    exact hb
  filter_upwards [hh] with b hb
  obtain ⟨n,hn⟩ := exists_nat_gt |b|
  exact fun y => (denseRange_denseSeq F).induction_on (p := fun w =>
    w ∈ closure (Set.range (G.B b))) y isClosed_closure (fun i => hb n i (abs_le.mp hn.le))

#print axioms dense_iff
#print axioms onto
#print axioms onto_iff

end ADM.Gowdy.VolumeUnitary
