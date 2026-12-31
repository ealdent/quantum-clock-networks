import TorusCanonicalShearGateWitness
import TorusMotionWindow
import SliceFluxResponse
import SliceWeylSix

/-! # A common radiation vacuum, six physical reference gravitons, two moving shears -/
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

namespace Synthesis
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Ports)
open ADM.Slice.Pair (Op)

variable {P Q : End} {α l : ℝ}

variable {D D' : Device} {e e' : ℝ} {L : Marks} {n k : ℕ}

open Regraph (cat cat_norm contrast visibility bright_eq)
open ADM.Slice.Branch.Coherent (select select_projection select_born)
variable {x y : ↥neutral}

open ADM.Slice.Branch (normalized normalized_unit)
open ADM.Slice.Branch.Coherent (align align_unit align_inner align_orthogonal half_scale)
variable {x' y' : ↥neutral}

open Regraph (Mark Datum Valid period quadrature records)
variable {U : Datum}
variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark)


def fundamental : Mark :=
  ⟨((fun i : Fin 3 => if i = 0 then 1 else 0),0),by
    intro h
    have g := congrFun h 0
    simp at g⟩

def blank (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p h : ℝ) :=
  pre Fock.six R a ρ j p h (Fock.embed Fock.ground)

/-- R and the optical system may be fixed first. The only difference
between inputs is the physical homogeneous pulse. -/
theorem vacuum (s : ℝ) {c : ℝ} (hc : c ≠ 0) (j : Fin 5) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧
    ∃ (M : ℕ → Marks), Tendsto M atTop atTop ∧
    ∃ p₁ T₁ ε₁ γ₁ p₂ T₂ ε₂ γ₂, ∃ q₁ : Launch u a j p₁ T₁ ε₁ γ₁,
      ∃ q₂ : Launch u a j p₂ T₂ ε₂ γ₂, ADM.Slice.Distinct.Separated q₁ q₂ ∧
      |p₁| < Δ ∧ |p₂| < |p₁| ∧ 0 < min T₁ T₂ ∧
      ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (R : ℕ)
        {U : Datum} (g : Valid U) (m : Mark) (d : ℝ), 0 < d →
        0 < margin w j p₁ d ∧
        ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
          ∀ t : ℝ, d ≤ |t| → |t| ≤ min T₁ T₂ →
          Witness (sensor Fock.six R M w β ρ j g m n k L h t)
            (blank R a ρ j p₁ h) (blank R a ρ j p₂ h) (margin w j p₁ d) := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w,hb⟩ := valid_window u
  obtain ⟨M,hm⟩ := exists_seq_tendsto (atTop : Filter Marks)
  obtain ⟨p₁,T₁,ε₁,γ₁,p₂,T₂,ε₂,γ₂,q₁,q₂,hp,hq,hs⟩ :=
    ADM.Slice.Distinct.launches w j hΔ
  refine ⟨u,a,w,hb,M,hm,p₁,T₁,ε₁,γ₁,p₂,T₂,ε₂,γ₂,q₁,q₂,hs,hp,hq,
    lt_min q₁.duration q₂.duration,fun β ρ R U g m d hd => ⟨margin_pos w q₁ hd,?_⟩⟩
  filter_upwards [witness q₁ q₂ w hb β ρ Fock.six R hm g m hs
    (isCompact_singleton (x:=Fock.embed Fock.ground)) hd] with n hn
  filter_upwards [hn] with k hk
  filter_upwards [hk] with L hL
  filter_upwards [hL] with h hh t ht ht'
  exact hh t ht ht' _ (mem_singleton _) Fock.ground_norm _ (mem_singleton _) Fock.ground_norm

#print axioms fundamental
#print axioms vacuum
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
