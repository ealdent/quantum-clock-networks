import TorusCanonicalShearGateErase

/-! # Simultaneous geometric and phase records for a physical binary experiment -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}

variable {A B : Wire} {b : ℝ → Surface.Trial} {r : ℝ → ℝ}

namespace Regraph
open ADM.Slice.Branch.Coherent (select select_apply select_fix select_projection)
variable {U : Datum} {x y : ↥neutral}

open ADM.Slice.Branch.Coherent (select_born projection_norm)
variable {W : End} {d₁ d₂ : ℝ} {μ ν : Word}

variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark) (hn : μ ≠ ν)


def portGap (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    {U : Datum} (g : Valid U) (m : Mark) (n : ℕ) (L : Marks) (h t : ℝ)
    (x y : ↥neutral) : ℝ :=
  ev x (measure J R M w β ρ j g m n L h t 1) - ev y (measure J R M w β ρ j g m n L h t 1)

def echoGap (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    {U : Datum} (g : Valid U) (m : Mark) (n : ℕ) (L : Marks) (h t : ℝ)
    (x y : ↥neutral) : ℝ :=
  visibility (trial J R M w β ρ j g m) (reference J R (quadrature g m)) n L h t x y

include q₁ q₂ hb hm hn in
theorem both (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ min T₁ T₂ →
      let x := branchKet J R a ρ j p₁ h μ
      let y := branchKet J R a ρ j p₂ h ν
      let d := pointer u a γ₁ j t
      let e := pointer u a γ₂ j t
      |portGap J R M w β ρ j g m n L h t x y - (response d - response e)| < δ ∧
      |echoGap J R M w β ρ j g m n L h t x y - (1+Real.cos (Real.sin d-Real.sin e))/2| < δ := by
  have f := (ShearGate.response q₁ w hb β ρ J R).time hm (quadrature g m) (period m) (-(1/4))
  have k : 0 < δ/10 := by positivity
  filter_upwards [records q₁ w hb β ρ J R hm g m
    (isCompact_singleton (x:=waveBasis μ)) k,records q₂ w hb β ρ J R hm g m
    (isCompact_singleton (x:=waveBasis ν)) k] with n h₁ h₂
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄] with h h₅ h₆ t ht
  obtain ⟨a₁,b₁⟩ := h₅ t (le_min_iff.mp ht).1 _ (mem_singleton _) (waveBasis.orthonormal.norm_eq_one μ)
  obtain ⟨a₂,b₂⟩ := h₆ t (le_min_iff.mp ht).2 _ (mem_singleton _) (waveBasis.orthonormal.norm_eq_one ν)
  dsimp only
  constructor
  · rw [portGap,branchKet,branchKet]
    rw [abs_lt] at a₁ a₂ ⊢
    constructor <;> linarith only [a₁,a₂,hδ]
  · have hx := branchKet_unit J R a ρ j p₁ h μ
    have hy := branchKet_unit J R a ρ j p₂ h ν
    have ho := branchKet_orth J R a ρ j p₁ p₂ h hn
    have err := contrast_error hx hy ho (f.loop_unit n L h t) b₁ b₂
    rw [neg_sub_neg,← Real.cos_neg,neg_sub] at err
    rw [echoGap,trial,visibility_eq (f.test.gate n L h t) (f.ref.gate n L h t) hx hy ho]
    rw [abs_le] at err
    rw [abs_lt]
    constructor <;> linarith only [err,hδ]

#print axioms both
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
