import SliceBlockLimitSites
import SliceBlockLimitMeter
import SliceReductionResponse
import SliceSpatialActionMetric

/-! # A zero lower-right block fails on the actual unshifted metric -/
noncomputable section
namespace ADM.Slice.Block.Limit
open Pair ContinuousLinearMap
open LocalAction.Torus (chord chord_gt_iff chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {U : X → F →ₗᵢ[ℂ] F} {B : X → E →L[ℂ] F} {G H : Op E} {δ : ℝ}

open Quantum Filter
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral)
open NeutralPoint (evolved gain evolved_entry_eq)
variable {s c a h t r D : ℝ} {u : Atlas s c}

theorem view_injective (P : TorusUnitary.Path E) (h t : ℝ) (hi : Function.Injective G) :
    Function.Injective (view P h G t) := by
  have inj (r s : ℝ) : Function.Injective (P.U h⁻¹ r s) := by
    intro x y he
    have h' := congrArg (P.U h⁻¹ s r) he
    rw [← mul_apply,← mul_apply,P.U_mul,P.U_self,one_apply,one_apply] at h'
    exact h'
  intro v w he
  exact inj 0 t (hi (inj t 0 he))

theorem metric_injective (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (hh : 0 < h) (t : ℝ) (x : X) :
    Function.Injective (evolved β ρ w h t x 0 1) := by
  intro v z he
  have hi := view_injective (Sharp.Free.path β ρ w h) h t (meter_injective w.pos hh ρ 2)
  apply hi
  change Kick.future β ρ w 2 h t v = Kick.future β ρ w 2 h t z
  rw [← evolved_entry_eq β ρ w h t x,smul_apply,smul_apply,he]

theorem metric_self (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h t : ℝ) (x : X) : IsSelfAdjoint (evolved β ρ w h t x 0 1) := by
  rw [← NeutralPoint.evolvedFull_compress]
  exact compress_selfAdjoint _ (NeutralPoint.evolvedFull_selfAdjoint _ _ _ _ _ _ _ _)

variable {U₀ : X → F →ₗᵢ[ℂ] F} {B₀ : X → ↥neutral →L[ℂ] F}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}

/-- The entire original commutator survives compression at the second
time, even if that block uses an arbitrary auxiliary field. -/
theorem metric_survives (hh : 0 < h) (hd : δ < 1)
    (hU : ∀ y, (∀ d, U₀ d y = y) → y = 0)
    (hb : ∀ d x v, U₀ d (B₀ x v) = B₀ (d+x) v)
    {o : X} (he : EqualTime (evolved β ρ w h r o 0 1) B₀ δ)
    (x : X) (H : Op ↥neutral) (C : ↥neutral →L[ℂ] F) :
    let G := evolved β ρ w h r o 0 1
    compress (J ↥neutral F) (A G (B₀ x)*A H C - A H C*A G (B₀ x)) = G*H-H*G := by
  intro G
  rw [comm,he.zero hU hb hd (metric_self _ _ _ _ _ _) (metric_injective _ _ _ hh _ _)]
  simp

/-- For small h this holds on the whole responsive time square. The
cutoff δ refers only to the first equal-time vector test. -/
theorem vacuum (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        {U : X → F →ₗᵢ[ℂ] F} {B : X → ↥neutral →L[ℂ] F} {r t δ : ℝ},
        |r| ≤ D → |t| ≤ D → δ < 1 →
        (∀ y, (∀ d, U d y = y) → y = 0) →
        (∀ d x v, U d (B x v) = B (d+x) v) →
        ∀ o, EqualTime (evolved β ρ w h r o 0 1) B δ →
        ∀ x y, ∀ Z : ↥neutral →L[ℂ] F,
          let G := evolved β ρ w h r o 0 1
          let H := evolved β ρ w h t y 0 1
          C*h*|t-r| ≤ ‖compress (J ↥neutral F) (A G (B x)*A H Z - A H Z*A G (B x))‖ := by
  obtain ⟨C,D,hC,hD,hf⟩ := Reduction.response w hb β ρ
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hf,self_mem_nhdsWithin] with h hh hpos F _ _ _ U B r t δ hr ht hd
    hU hm o he x y Z
  dsimp only
  rw [metric_survives (show 0 < h from hpos) hd hU hm he]
  exact hh.lower r t hr ht o y

#print axioms metric_injective
#print axioms metric_self
#print axioms metric_survives
#print axioms vacuum
end ADM.Slice.Block.Limit
