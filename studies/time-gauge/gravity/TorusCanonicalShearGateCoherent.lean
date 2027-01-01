import TorusCanonicalShearGateFringe

/-! # Coherence after the reading, including disturbance from unread clicks -/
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


/-- Marginal after summing over both outcomes of the shear measurement.
After reversing the evolution and preparation, interfere I with S. -/
def visibility (i : Site) (F : Gate ↥neutral) (A : Fin 2 → End) (x : ↥neutral) :=
  fringe i (echo F A 0 x) + fringe i (echo F A 1 x)

theorem recorded (i : Site) (F : Gate ↥neutral) (A : Fin 2 → End) (x : ↥neutral) :
    visibility i F A x =
      ∑ b : Fin 2, ‖(fork (S i) 0 * echo F A b) x‖^2 := by
  rw [Fin.sum_univ_two]
  rfl

/-- With the detector absent, undoing both evolutions restores the original
visibility exactly on each phase and every h. -/
theorem unmeasured (i : Site) (F : Gate ↥neutral) (x y : ℂ) :
    fringe i (F.symm (F (input i x y))) = (‖x‖^2+‖y‖^2)/2 + (conj x*y).re := by
  rw [LinearIsometryEquiv.symm_apply_apply,fringe_input]


variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (i : Site)

include q₁ q₂ hb in
theorem coherent {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ min T₁ T₂ →
      ∀ ν : ℝ, |ν| ≤ K → ∀ x y : ℂ, ‖x‖^2 + ‖y‖^2 = 1 → ∀ k : Site,
      |visibility i (run w β ρ j i p₁ p₂ h t) (pulseAt k a ρ j h ν) (input i x y) -
        retained ν (Readout.pointer u a γ₁ j t) (Readout.pointer u a γ₂ j t) x y| < δ := by
  have h₄ : 0 < δ/4 := by positivity
  filter_upwards [uniform q₁ q₂ w hb β ρ i hK h₄] with h hu t ht ν hν x y hxy k
  let F := run w β ρ j i p₁ p₂ h t
  let A := pulseAt k a ρ j h ν
  let target := predict i ν (Readout.pointer u a γ₁ j t) (Readout.pointer u a γ₂ j t) x y
  have hstep (b : Fin 2) :
      |fringe i (echo F A b (input i x y)) - fringe i (target b)| < δ/2 := by
    have hx := op_contract (echo_complete F (pulseAt_complete k a ρ j h ν)) b (input i x y)
    rw [input_unit i hxy] at hx
    exact lt_of_le_of_lt (fringe_stable i hx (predict_bound i ν _ _ hxy b))
      ((mul_lt_mul_of_pos_left (hu t ht ν hν x y hxy k b)
        (by norm_num : (0:ℝ) < 2)).trans_eq (by ring))
  rw [visibility,← fringes i,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (hstep 0) (hstep 1)).trans_eq (add_halves δ))

#print axioms recorded
#print axioms unmeasured
#print axioms coherent
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
