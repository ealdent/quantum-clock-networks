import GowdyVolumeGraphPhysical

/-! # Cyclic invariants of the full signed-scale direct integral
The wave-space fixed vectors form a closed subspace. Taking that space
first gives exactly the invariant part of the direct integral, with the
same evolution at every pair of log-area times.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

def embed : Kin (fixed A) →ₗᵢ[ℂ] Kin E where
  __ := (fixed A).subtypeL.compLpₗ 2 volume
  norm_map' x := by
    change ‖(fixed A).subtypeL.compLp x‖ = ‖x‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [(fixed A).subtypeL.coeFn_compLp' x] with k hk
    rw [hk]
    rfl

theorem embed_ae (x : Kin (fixed A)) : ⇑(embed A x) =ᵐ[volume] fun k => (x k : E) :=
  (fixed A).subtypeL.coeFn_compLp' x

def translate := A.turn.toLinearIsometry.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)

theorem translate_ae (x : Kin E) :
    ⇑(translate A x) =ᵐ[volume] fun k => A.turn (x k) :=
  A.turn.toLinearIsometry.toContinuousLinearMap.coeFn_compLp' x

theorem invariant_iff (x : Kin E) :
    translate A x = x ↔ ∀ᵐ k : ℝ ∂volume, x k ∈ fixed A := by
  constructor
  · intro h
    have e := translate_ae A x
    rw [h] at e
    filter_upwards [e] with k hk
    exact (mem_fixed A _).mpr hk.symm
  · intro h
    apply Lp.ext
    filter_upwards [h,translate_ae A x] with k hk he
    exact he.trans ((mem_fixed A _).mp hk)

theorem invariant_iff_range (x : Kin E) :
    translate A x = x ↔ ∃ y : Kin (fixed A), embed A y = x := by
  rw [invariant_iff]
  constructor
  · intro h
    refine ⟨(fixed A).orthogonalProjection.compLp x,?_⟩
    apply Lp.ext
    filter_upwards [h,embed_ae A ((fixed A).orthogonalProjection.compLp x),
      (fixed A).orthogonalProjection.coeFn_compLp' x] with k hk he hp
    rw [he,hp]
    exact congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self
      (⟨x k,hk⟩ : fixed A))
  · rintro ⟨y,rfl⟩
    filter_upwards [embed_ae A y] with k hk
    rw [hk]
    exact (y k).property

theorem dynamics_turn (a b : ℝ) (x : Kin E) :
    translate A ((dynamics (model A)).U a b x) = (dynamics (model A)).U a b (translate A x) := by
  apply Lp.ext
  filter_upwards [translate_ae A ((dynamics (model A)).U a b x),
    dynamics_ae (model A) a b x,dynamics_ae (model A) a b (translate A x),translate_ae A x]
    with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,U_turn]

theorem physical_dynamics (a b : ℝ) (x : Kin (fixed A)) :
    embed A ((dynamics (physical A)).U a b x) = (dynamics (model A)).U a b (embed A x) := by
  apply Lp.ext
  filter_upwards [embed_ae A ((dynamics (physical A)).U a b x),
    dynamics_ae (physical A) a b x,dynamics_ae (model A) a b (embed A x),embed_ae A x]
    with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,physical_U]

#print axioms embed
#print axioms embed_ae
#print axioms translate
#print axioms translate_ae
#print axioms invariant_iff
#print axioms invariant_iff_range
#print axioms dynamics_turn
#print axioms physical_dynamics

end ADM.Gowdy.VolumeGraph
