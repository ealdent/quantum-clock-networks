import GowdyVolumeUnitaryKernel

/-! # The exact physical range, even for varying kernel and nonclosed fibre ranges -/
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

open scoped InnerProductSpace ComplexConjugate
open VolumeSpan (X Z at_launch at_volume modulate_ready f_true f_false g_true g_false first_ne second_ne)
open ArealFree (W)
variable {Y : Kin (Fibre E F)} {c : ℝ}

def Admissible (Y : Kin (Fibre E F)) : Prop :=
  ∀ᵐ b : ℝ, (Y b).ofLp.2 ∈ closure (Set.range (G.B b))

theorem admissible_closed : IsClosed {Y : Kin (Fibre E F) | Admissible G Y} := by
  apply IsSeqClosed.isClosed
  intro u y hu hy
  obtain ⟨φ,_,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  have hh : ∀ᵐ b : ℝ, ∀ n : ℕ, (u n b).ofLp.2 ∈ closure (Set.range (G.B b)) :=
    ae_all_iff.mpr hu
  change Admissible G y
  filter_upwards [ht,hh] with b h h'
  have ht' := ((WithLp.prod_continuous_ofLp 2 E F).snd.tendsto _).comp h
  exact isClosed_closure.mem_of_tendsto ht' (Eventually.of_forall fun n => h' (φ n))

theorem admissible (c : ℝ) (x : Kin E) : Admissible G (chart G c x) := by
  refine core_dense.denseRange_val.induction_on (p := fun y => Admissible G (chart G c y)) x
    ((admissible_closed G).preimage (chart G c).continuous) ?_
  intro v
  obtain ⟨z,hz,R,hR,hx,hb⟩ := v.property
  filter_upwards [chart_ae G c hR hz hx hb] with b h
  rw [h]
  exact subset_closure ⟨T R c ((history A).U 0 b z),rfl⟩

theorem in_image (c : ℝ) (hy : Admissible G Y) : Y ∈ image G c := by
  have hc : (image G c).topologicalClosure = image G c := SetLike.coe_injective
    (image_closed G c).closure_eq
  rw [← hc,← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro Z hZ
  rw [L2.inner_def]
  have hh : (fun b : ℝ => ⟪Z b,Y b⟫_ℂ) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hy,orthogonal_first G hZ,orthogonal_second G hZ] with b hb h₁ h₂
    rw [WithLp.prod_inner_apply,h₁,inner_zero_left,zero_add]
    refine closure_minimal (t := {w : F | ⟪(Z b).ofLp.2,w⟫_ℂ = 0}) ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hb
    rintro _ ⟨v,rfl⟩
    change ⟪(Z b).ofLp.2,G.B b v⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left,h₂,inner_zero_left]
  rw [integral_congr_ae hh,integral_zero]

theorem range_iff (c : ℝ) (Y : Kin (Fibre E F)) :
    (∃ x, chart G c x = Y) ↔ ∀ᵐ b : ℝ, (Y b).ofLp.2 ∈ closure (Set.range (G.B b)) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact admissible G c x
  · exact in_image G c

#print axioms Admissible
#print axioms admissible_closed
#print axioms admissible
#print axioms in_image
#print axioms range_iff

end ADM.Gowdy.VolumeUnitary
