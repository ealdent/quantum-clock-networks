import TorusShearUniformTest

/-! # Why the hidden orientation must be stable across repetitions -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open Synthesis
open Pair.Sample (ev ev_eq)
open Trials

private theorem exchange_sum (A : End) (x y : ↥neutral) :
    ev (Regraph.cat x y Complex.I) A + ev (Regraph.cat y x Complex.I) A =
      ev x A + ev y A := by
  have h : ⟪Regraph.cat x y Complex.I,A (Regraph.cat x y Complex.I)⟫_ℂ +
      ⟪Regraph.cat y x Complex.I,A (Regraph.cat y x Complex.I)⟫_ℂ =
      ⟪x,A x⟫_ℂ + ⟪y,A y⟫_ℂ := by
    simp only [Regraph.cat,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,map_mul,half_conj,Complex.conj_I]
    ring_nf
    rw [half_sq,Complex.I_sq]
    ring
  rw [ev_eq,ev_eq,ev_eq,ev_eq,← Complex.add_re,h,Complex.add_re]

/-- A fair hidden reversal before each preparation erases the coherence
distinction exactly, even for nonorthogonal branches and arbitrary effects. -/
theorem random_orientation (j : Fin 5) (x : ↥neutral) (A : End) :
    (ev (mixer (mirror j) x) A + ev (mixer (mirror j) (mirror j x)) A)/2 =
      (ev x A + ev (mirror j x) A)/2 := by
  have he : mirror j (mirror j x) = x := by
    rw [← ContinuousLinearMap.mul_apply,mirror_sq]
    rfl
  rw [mixer_cat (Q:=mirror j) (x:=x) rfl,mixer_cat he,exchange_sum]

def phaseLaw (j : Fin 5) (x : ↥neutral) {l : ℕ} (F : Fin l → End) (i : Fin l) :=
  ev (mixer (mirror j) x) (F i)

def splitLaw (j : Fin 5) (x : ↥neutral) {l : ℕ} (F : Fin l → End) (i : Fin l) :=
  (ev x (F i) + ev (mirror j x) (F i))/2

theorem randomized_records (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h p : ℝ) (x : Fock.Space) {l N : ℕ} (F : Fin l → End)
    (r : Record (Fin l) N) :
    let X := fun p => pre J R a ρ j p h x
    Trials.weight (fun i => (phaseLaw j (X p) F i + phaseLaw j (X (-p)) F i)/2) r =
      Trials.weight (splitLaw j (X p) F) r := by
  dsimp only
  rw [← mirror_switch]
  exact congrArg (fun f => Trials.weight f r) (funext fun i => random_orientation j _ (F i))

#print axioms random_orientation
#print axioms randomized_records
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
