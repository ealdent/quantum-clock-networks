import TorusCanonicalShearGatePhaseMark

/-! # Physical parity scores uniformly approximate all initial phases -/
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

open Successive (fork_plus fork_minus)
variable {Z : Device} {v v' : Port}

variable {z : ℂ} {d₁ d₂ : ℝ}

theorem score_accuracy (hD : D ∈ unitary Device) (hQ : Q ∈ unitary End)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ) (he : δ < 1) (hs : Q x = y) (ht : Q y = x)
    (h : ‖D (start x) - phase d₁ • start x‖ ≤ δ)
    (k : ‖D (start y) - phase d₂ • start y‖ ≤ δ) (hz : ‖z‖ = 1) :
    |score D (plain hQ) (state x y z) - parityLaw d₁ d₂ z| ≤ 6*δ := by
  have hZ := (plain_sim hQ).unit
  have h₁ : ‖D (start (cat x y z))‖ ≤ 2 := by
    change ‖asGate hD _‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
    exact cat_le_two hx hy hz
  have h₂ : ‖start (cat (phase d₁ • x) (phase d₂ • y) z)‖ ≤ 2 := by
    rw [LinearIsometry.norm_map]
    apply cat_le_two _ _ hz <;> simp only [norm_smul,phase_norm,hx,hy,one_mul]
  have h₃ := (pass_cost hZ h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (shifted_cat hz h k) (by norm_num))
  have h₄ := phase_cat_weight hQ hx hy hxy hs ht d₁ d₂ hz
  have h₅ := phase_cat_weight hQ hx hy hxy hs ht 0 0 hz
  rw [phase_zero,one_smul,one_smul] at h₅
  refine (abs_sub_le _ _ _).trans ((add_le_add (score_state hD hZ hx hy hxy he hz)
    (le_refl _)).trans ?_)
  rw [score_eq,parityLaw]
  rw [← le_sub_iff_add_le',abs_le]
  rw [abs_le] at h₃ h₄ h₅
  constructor <;> linarith only [h₃,h₄,h₅]

theorem Sim.phase_vector (f : Sim D P e) (hx : ‖x‖ = 1)
    (h : ‖P x - phase d₁ • x‖ < δ) :
    ‖D (start x) - phase d₁ • start x‖ ≤ e+δ := by
  have h₁ := f.error x
  rw [hx,mul_one] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (start (P x)) _).trans
    (add_le_add h₁ ?_)
  rw [← map_smul,← map_sub,LinearIsometry.norm_map]
  exact h.le

theorem parity_contrast (d e : ℝ) :
    parityLaw (-Real.sin d) (-Real.sin e) 1 - parityLaw (-Real.sin d) (-Real.sin e) (-1) =
    visibilityLaw d e := by
  rw [parityLaw,parityLaw,visibilityLaw,← sub_div,add_sub_add_comm,fringeValue,fringeValue,
    fringeValue,fringeValue,Regraph.phase_contrast,Regraph.phase_contrast,
    sub_self,Real.cos_zero,neg_sub_neg,← Real.cos_neg,neg_sub,add_comm]

#print axioms score_accuracy
#print axioms parity_contrast
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
