import TorusCanonicalAutonomousStamped
import TorusCanonicalAutonomousCapacity
/-! # Necessary program size for autonomous first-stop records -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


open scoped Classical

/-- The only comparison with a competing protocol is on its printed
first stopping index. The outcome none can include aborts or no display.
Priors and conditioning on successful completion are not used. -/
def reproducible (R : Protocol P L Y) (h : ℝ) (k : ℕ)
    (X : Address k → Deck (Preset k) (Console R h k))
    {F τ : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype τ]
    (encode₀ : Address k → F) (T : τ → F →L[ℂ] F) (decode : τ → Option ℕ) (η : ℝ) : Prop :=
  ∀ j S, |readFirst R h k (X j) S -
    ∑ o, if ∃ n ∈ S, decode o = some n then
      (⟪encode₀ j,T o (encode₀ j)⟫_ℂ).re else 0| ≤ η

/-- The dependence on the initial phase can enter only through one
finite-dimensional program. It need not be orthogonal. Compression along
any fixed isometry allows arbitrary common apparatus and environment. -/
def memoryCost (R : Protocol P L Y) (h : ℝ) (k : ℕ)
    (X : Address k → Deck (Preset k) (Console R h k)) (ε : ℝ) : Prop :=
  ∀ (F τ : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [Fintype τ] (encode₀ : Address k → F) (T : τ → F →L[ℂ] F)
    (decode : τ → Option ℕ) (η : ℝ), (∀ j, ‖encode₀ j‖ = 1) →
    (∀ o v, 0 ≤ (⟪v,T o v⟫_ℂ).re) → (∀ v, ∑ o, (⟪v,T o v⟫_ℂ).re ≤ ‖v‖^2) →
    reproducible R h k X encode₀ T decode η →
    (((k/70+1:ℕ):ℝ) * (1 - ε - η) ≤ (Module.finrank ℂ F:ℝ))

theorem memoryCost_of_windows (ha : 0 < a) (hk : 2 ≤ k)
    (X : Address k → Deck (Preset k) (Console R h k))
    (hh : ∀ j, 1 - ε < readFirst R h k (X j) (indices r k (distinguish a k j))) :
    memoryCost R h k X ε := by
  intro F τ _ _ _ _ states T decode η hx ht hm he
  let accepts (j : Address k) (o : τ) := ∃ n ∈ indices r k (distinguish a k j), decode o = some n
  have hu (i j : Address k) (o : τ) (hi : accepts i o) (hj : accepts j o) : i = j := by
    obtain ⟨n,hn,h₀⟩ := hi
    obtain ⟨m,hm,h₁⟩ := hj
    have hn' : n = m := Option.some.inj (h₀.symm.trans h₁)
    subst m
    by_contra hne
    exact Set.disjoint_left.mp (distinguished (r:=r) ha (by omega : 0<k) hne) hn hm
  have hp (j : Address k) : 1 - ε - η ≤
      ∑ o, if accepts j o then (⟪states j,T o (states j)⟫_ℂ).re else 0 := by
    have hj := (abs_le.mp (he j (indices r k (distinguish a k j)))).2
    unfold accepts
    linarith only [hh j,hj]
  simpa only [Address,Fintype.card_fin] using capacity accepts hu T ht hm states hx hp

#print axioms memoryCost_of_windows

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
