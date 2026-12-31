import TorusCanonicalShearGateCalibration

/-! # Reversing the second order reads the phase, without a path measurement -/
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


def unwind (A B : Wire) : Wire := fun n L h t =>
  star (B n L h t * A n L h t) * (A n L h t * B n L h t)

theorem Compares.loop_unit (f : Compares J R a ρ j p T A B b r)
    (n : ℕ) (L : Marks) (h t : ℝ) : unwind A B n L h t ∈ unitary End := by
  have hu := f.test.gate n L h t
  have hv := f.ref.gate n L h t
  refine (unitary End).mul_mem ?_ ((unitary End).mul_mem hu hv)
  rw [unitary.mem_iff]
  erw [star_star (B n L h t * A n L h t)]
  exact And.symm (unitary.mem_iff.mp ((unitary End).mul_mem hv hu))

theorem Compares.loop (f : Compares J R a ρ j p T A B b r)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      ‖unwind A B n L h t (pre J R a ρ j p h x) -
        (b t).phase (r t) • pre J R a ρ j p h x‖ < δ := by
  filter_upwards [(f.test.chain f.ref).limit hK (half_pos hδ),
    (f.ref.chain f.test).limit hK (half_pos hδ)] with n h₁ h₂
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄] with h hh hk t ht x hx
  refine Causal.Report.loop (U:=A n L h t) (V:=B n L h t)
    ⟨f.test.gate n L h t,f.ref.gate n L h t,(b t).phase_norm _,?_⟩
  have h₁ := hh t ht x hx
  have h₂ := hk t ht x hx
  rw [(b t).exchange,ContinuousLinearMap.smul_apply,map_smul] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((b t).phase (r t) • pre J R a ρ j p h
      (((b t).standard.ideal (b t).strength * (b t).detector.ideal (r t)) x)) _).trans_lt ?_
  rw [← smul_sub,norm_smul,(b t).phase_norm,one_mul,norm_sub_rev (pre J R a ρ j p h _)]
  exact (add_lt_add h₁ h₂).trans_eq (add_halves _)

namespace Regraph

abbrev Mark := ADM.Slice.GraphFlux.Label
abbrev Datum := TorusSpace.R
abbrev Valid := ADM.Slice.GraphFlux.Spacelike
variable {U : Datum} {g : Valid U} {m : Mark}

def trial (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    {U : Datum} (g : Valid U) (m : Mark) : Wire :=
  delayedTrial J R M (sampleAt w β ρ j) (quadrature g m) (period m) (-(1/4))

def compare (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    {U : Datum} (g : Valid U) (m : Mark) : Wire :=
  unwind (trial J R M w β ρ j g m) (reference J R (quadrature g m))

def measure (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    {U : Datum} (g : Valid U) (m : Mark) (n : ℕ) (L : Marks) (h t : ℝ) :=
  asks w β ρ j J R M (quadrature g m) (period m) (-(1/4)) n L h t

theorem records (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ)
    (hm : Tendsto M atTop atTop) (g : Valid U) (m : Mark)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ‖x‖ = 1 →
      let d := pointer u a γ j t
      let v := pre J R a ρ j p h x
      |ev v (measure J R M w β ρ j g m n L h t 1) - response d| < δ ∧
      ‖compare J R M w β ρ j g m n L h t v - phase (-Real.sin d) • v‖ < δ := by
  have f := (ShearGate.response q w hb β ρ J R).time hm (quadrature g m) (period m) (-(1/4))
  filter_upwards [f.yes hK hδ,f.loop hK hδ] with n h₁ h₂
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄] with h hh hk t ht x hx hx'
  have hq := hh t ht x hx
  have hl := hk t ht x hx
  rw [quadrature_phase] at hl
  dsimp only
  rw [← quadrature_yes g m _ hx']
  exact ⟨hq,hl⟩

#print axioms records
#print axioms Compares.loop_unit
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
