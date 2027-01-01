import SliceTrivializeRead

/-! # Directional observations compared in the initial fiber -/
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
  {S : Surface → Prop} {Z : Surface → Ω → Surface} {p : C(Ω,ℝ)} {v : E}

/-- Rank-one first derivatives expressed by transporting the nearby value back
to the surface at which the generator is evaluated. -/
def Parallel (T : Transport E) (Ψ : Surface → E) (A : Surface)
    (Z : Ω → Surface) (p : C(Ω,ℝ)) (v : E) : Prop :=
  ∀ ξ, HasDerivAt (fun t => T.move A (line A (Z ξ) t) (Ψ (line A (Z ξ) t))) (p ξ • v) 0

omit [CompleteSpace E] in
private theorem deriv_unitary {φ : ℝ → E} {r : ℝ} (W : E ≃ₗᵢ[ℂ] E)
    (hd : HasDerivAt φ (r • v) 0) :
    HasDerivAt (fun t => W (φ t)) (r • W v) 0 := by
  have h₁ := (W.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 hd
  change HasDerivAt (fun t => W (φ t)) (W (r • v)) 0 at h₁
  simpa only [← Complex.coe_smul,map_smul] using h₁

omit [CompleteSpace E] [CompactSpace Ω] in
theorem parallel_iff {Ψ : Surface → E} {Z : Ω → Surface} :
    Parallel T Ψ A Z p v ↔ Along (T.pull Ψ) A Z p (T.move 0 A v) := by
  constructor
  · intro hp ξ
    have he := deriv_unitary (T.move 0 A) (hp ξ)
    simp only [T.cocycle] at he
    exact he
  · intro he ξ
    have hp := deriv_unitary (T.move A 0) (he ξ)
    change HasDerivAt (fun t => T.move A 0 (T.move 0 (line A (Z ξ) t)
      (Ψ (line A (Z ξ) t)))) (p ξ • T.move A 0 (T.move 0 A v)) 0 at hp
    rw [T.undo] at hp
    simpa only [T.cocycle] using hp

omit [CompleteSpace E] [CompactSpace Ω] in
theorem parallel_symm {Φ : ↥(T.space 𝒟)} {Z : Ω → Surface}
    (hd : Along Φ.val A Z p v) :
    Parallel T ((T.coord 𝒟).symm Φ).val A Z p (T.move A 0 v) := by
  rw [parallel_iff,T.undo]
  have he : T.pull ((T.coord 𝒟).symm Φ).val = Φ.val :=
    congrArg Subtype.val ((T.coord 𝒟).apply_symm_apply Φ)
  rwa [he]

/-- The local action only has to be known on factorizable derivatives.
There is no bound uniform in A on the zeroth-order terms. -/
def Action (T : Transport E) (U : Set Surface) (M : Surface → X → Readout Ω E)
    (x : X) (S : Surface → Prop) (Z : Surface → Ω → Surface) (k : ℂ)
    (B : Surface → Op E) (K : Module.End ℂ ↥𝒟) : Prop :=
  ∀ (Ψ : ↥𝒟) A, A ∈ U → S A → ∀ p v, Parallel T Ψ.val A (Z A) p v →
    (K Ψ).val A = k • (M A x).avg p v + B A (Ψ.val A)

theorem Action.read (α : Action T U M x S Z k B K) (hc : T.Coherent U M)
    (Φ : ↥(T.space 𝒟)) (A : Surface) (ha : A ∈ U) (hs : S A) (p : C(Ω,ℝ)) (v : E)
    (hd : Along Φ.val A (Z A) p v) :
    (T.gen K Φ).val A = k • (T.event U M (A x)).avg p v + T.back A (B A) (Φ.val A) := by
  rw [T.gen_apply,α _ A ha hs _ _ (parallel_symm hd),map_add,map_smul,T.coord_symm,
    Transport.event_apply hc ha,T.back_apply]

theorem Action.principal (α : Action T U M x S Z k 0 K) (hc : T.Coherent U M)
    (Φ : ↥(T.space 𝒟)) (A : Surface) (ha : A ∈ U) (hs : S A) (p : C(Ω,ℝ)) (v : E)
    (hd : Along Φ.val A (Z A) p v) :
    (T.gen K Φ).val A = k • (T.event U M (A x)).avg p v := by
  rw [α.read hc Φ A ha hs p v hd,T.back_apply]
  simp

#print axioms parallel_iff
#print axioms Action.read
#print axioms Action.principal
end ADM.Slice.Trivialize
