import TorusCanonicalShearGateDigitalPort

/-! # Graph statistics from finite products of univariate pulses -/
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

variable (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
  (b : Surface.Trial) (l r : ℝ) (n : ℕ) (L : Marks) (h t : ℝ)


theorem ask_cost {k : ℕ} (hk : 1 ≤ k) (x : ↥neutral) :
    |yes (controls J R M w β ρ j b l r n L h t k) x -
      ev x (asks w β ρ j J R M b l r n L h t 1)| ≤ budget M l n/k * ‖x‖^2 := by
  have hd := (controls_cost J R M w β ρ j b l r n L h t hk).yes_cost x
  have hy := sampleAt_sa w β ρ j h t
  have hz := IsSelfAdjoint.one End
  have hp : delayedTrial J R M (sampleAt w β ρ j) b l r n L h t ∈ unitary End :=
    (unitary End).mul_mem ((unitary End).mul_mem (advance_unit J R (M n) L hy (-l))
      (send_unit J R n L hz b.detector r)) (advance_unit J R (M n) L hy l)
  have hq : reference J R b n L h t ∈ unitary End :=
    send_unit J R n L hz b.standard b.strength
  rw [unwind,matches_yes hp hq] at hd
  exact hd

theorem cheap (C B : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ |C/k| * B < δ := by
  have z : Tendsto (fun k : ℕ => C/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have p := z.abs.mul_const B
  rw [abs_zero,zero_mul] at p
  exact (eventually_ge_atTop 1).and (p.eventually (gt_mem_nhds hδ))

theorem digital_graph (q : Launch u a j p T ε γ) (hb : WaveBounds u a)
    (hm : Tendsto M atTop atTop) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ L : Marks in atTop,
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
    ∀ (g : TorusAtlas.Gauge u) (y : ADM.Slice.X),
      let d := ADM.Slice.Branch.Tensor.ratio a j
        ((ADM.Slice.Einstein.segmentFrame g (ADM.Slice.Signal.segment q)).g (t,y))
      |yes (controls J R M w β ρ j b l r n L h t k) (pre J R a ρ j p h x) -
        chance b.admissible x b.index (Regraph.later b.test.T (l*d)) b.test.F r| < δ := by
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  have he := half_pos hδ
  filter_upwards [graph q w hb β ρ J R hm b l r hK he] with n hn
  filter_upwards [cheap (budget M l n) (B^2) he] with k hk
  filter_upwards [hn] with L hL
  filter_upwards [hL] with h hh t ht x hx g y
  have hg := hh t ht x hx g y
  have hc := ask_cost J R M w β ρ j b l r n L h t hk.1 (pre J R a ρ j p h x)
  rw [LinearIsometry.norm_map] at hc
  have hd := hc.trans_lt (lt_of_le_of_lt
    (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) (hB x hx) 2)
      (sq_nonneg _) (abs_nonneg _)) hk.2)
  dsimp only at hg ⊢
  rw [abs_lt] at hd hg ⊢
  constructor <;> linarith only [hd,hg]

#print axioms digital_graph
#print axioms ask_cost
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
