import TorusCanonicalShearGateWire

/-! # A fixed graph pulse conjugated by a gravity-controlled time displacement -/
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


def delayed (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (Y Z : ℝ → ℝ → End)
    (b : Source) (l r : ℝ) : Wire :=
  fun n L h t => retime J R M Y (-l) n L h t * ray J R Z b r n L h t *
    retime J R M Y l n L h t

theorem Response.delayed (f : Response J R a ρ j p T Y d)
    (g : Response J R a ρ j p T Z e) (hm : Tendsto M atTop atTop)
    (b : Source) (l r : ℝ) :
    Realizes J R a ρ j p T (ShearGate.delayed J R M Y Z b l r)
      (fun t => (Regraph.slide b (l*d t)).ideal (r*e t)) := by
  have hu := ((f.retime hm (-l)).chain (g.ray b r)).chain (f.retime hm l)
  simp only [Regraph.slide_ideal,neg_mul] at hu ⊢
  exact hu

theorem bare (b : Source) (r : ℝ) :
    Realizes J R a ρ j p T (ray J R (fun _ _ => 1) b r) (fun _ => b.ideal r) := by
  simpa only [mul_one] using (standard (J:=J) (R:=R) (a:=a) (ρ:=ρ) (j:=j)
    (p:=p) (T:=T)).ray b r

/-- A port test with the reference held fixed. Only the test pulse is translated. -/
def delayedTrial (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (Y : ℝ → ℝ → End)
    (b : Surface.Trial) (l r : ℝ) : Wire :=
  delayed J R M Y (fun _ _ => 1) b.detector l r

theorem Response.delayedTrial (f : Response J R a ρ j p T Y d)
    (hm : Tendsto M atTop atTop) (b : Surface.Trial) (l r : ℝ) :
    Realizes J R a ρ j p T (ShearGate.delayedTrial J R M Y b l r)
      (fun t => (Regraph.move b (l*d t)).detector.ideal r) := by
  simp only [Regraph.detector]
  simpa only [mul_one] using f.delayed standard hm b.detector l r

def reference (J : Reserve E) (R : ℕ) (b : Surface.Trial) : Wire :=
  ray J R (fun _ _ => 1) b.standard b.strength

theorem reference_realizes (b : Surface.Trial) :
    Realizes J R a ρ j p T (reference J R b) (fun _ => b.standard.ideal b.strength) :=
  bare _ _

#print axioms Response.delayed
#print axioms Response.delayedTrial
#print axioms reference_realizes
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
