import SliceTrivializeRule

/-! # Two-site tests under arbitrary changes of unitary coordinates -/
noncomputable section
namespace ADM.Slice.Trivialize
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily Along)
open Endpoint.TwoSite (FitsAt Fits Pulses periodic probe)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {h : ℝ}
  {x y : X} {P Q : X → ℝ} {l : Cov} {B : Surface → Op E} {k : ℂ}
variable {T : Transport E}

omit [CompleteSpace E] in
/-- A derivative equal to zero at a zero value survives *any* unitary change
of coordinates, without differentiating that change. -/
theorem flat_curve (W : ℝ → E ≃ₗᵢ[ℂ] E) {φ : ℝ → E} (hz : φ 0 = 0)
    (hd : HasDerivAt φ 0 0) : HasDerivAt (fun t => W t (φ t)) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at hd ⊢
  simpa only [hz,map_zero,sub_zero,smul_zero,LinearIsometryEquiv.norm_map] using hd

omit [CompleteSpace E] [CompactSpace Ω] [TopologicalSpace Ω] in
theorem Transport.flat (T : Transport E) (hf : LocalAction.Flat U F x y K) :
    LocalAction.Flat U F x y (T.gen K) := by
  intro Φ A hA ha hz hd
  rw [T.gen_apply,hf _ A hA ha,map_zero]
  · rw [T.coord_symm,hz,map_zero]
  · intro D
    exact flat_curve (fun t => T.move (line A D t) 0)
      (by simpa only [line_zero] using hz) (hd D)

/-- The affine factors refer to the two geometric sites, but the vector
is transported through the changing representation. -/
def product (T : Transport E) (x y : X) (A : Surface) (μ ν : V →L[ℝ] ℝ)
    (v : E) (G : Surface) : E :=
  (μ (G x - A x) * ν (G y - A y)) • T.move G 0 v

omit [CompleteSpace E] in
theorem pull_product (T : Transport E) (x y : X) (A : Surface) (μ ν : V →L[ℝ] ℝ) (v : E) :
    T.pull (product T x y A μ ν v) = probe x y A μ ν v := by
  funext G
  change T.move 0 G (_ • T.move G 0 v) = _ • v
  rw [← Complex.coe_smul,map_smul,T.undo,Complex.coe_smul]

/-- The mixed commutator need only kill ordinary first-order flat sections.
The domain and profiles can be chosen independently for each separated pair. -/
def Paired (T : Transport E) (U : Set Surface) (F : Ω → Frame)
    (M : Surface → X → Readout Ω E) (h : ℝ) : Prop :=
  ∀ x y, SlopeSeparated x y →
    ∃ (P Q : X → ℝ) (𝒟 : Submodule ℂ (Surface → E)) (K L : Module.End ℂ ↥𝒟)
      (B C : Surface → Op E),
      Pulses P Q x y ∧ periodic P ∧ periodic Q ∧
      (∀ A ∈ U, Endpoint.TwoSite.Fits F x y A → ∀ μ ν v, product T x y A μ ν v ∈ 𝒟) ∧
      Action T U M x (Endpoint.TwoSite.Fits F x y) (fun A ξ => deform (F ξ) P 0 A)
        (-Complex.I * (h:ℂ)) B K ∧
      Action T U M y (Endpoint.TwoSite.Fits F y x) (fun A ξ => deform (F ξ) Q 0 A)
        (-Complex.I * (h:ℂ)) C L ∧
      LocalAction.Flat U F x y (K*L-L*K)

theorem Paired.fixed (rp : Paired T U F M h) (hc : T.Coherent U M) :
    Events.Paired U F (T.event U M) h := by
  intro x y hxy
  obtain ⟨P,Q,𝒟,K,L,B,C,hp,hP,hQ,hprod,hK,hL,hf⟩ := rp x y hxy
  refine ⟨P,Q,T.space 𝒟,T.gen K,T.gen L,hp,hP,hQ,?_,⟨fun A => T.back A (B A),
    hK.read hc⟩,⟨fun A => T.back A (C A),hL.read hc⟩,?_⟩
  · intro A hA ha μ ν v
    exact ⟨_,hprod A hA ha μ ν v,pull_product T x y A μ ν v⟩
  · rw [← T.bracket]
    exact T.flat hf

#print axioms flat_curve
#print axioms Transport.flat
#print axioms Paired.fixed
end ADM.Slice.Trivialize
