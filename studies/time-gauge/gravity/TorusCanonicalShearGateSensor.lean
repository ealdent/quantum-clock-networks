import TorusCanonicalShearGateSameWave

/-! # Uniform simultaneous statistics for the separately addressable pulse circuit -/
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


/-- A fixed quadrature mode on any spacelike graph, with no launch parameter
in the circuit. The only uses of t are calls to the evolution and its inverse. -/
def sensor (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    {U : Datum} (g : Valid U) (m : Mark) (n k : ℕ) (L : Marks) (h t : ℝ) : Device :=
  controls J R M w β ρ j (Regraph.quadrature g m) (period m) (-(1/4)) n L h t k

def visibilityLaw (d e : ℝ) := (1+Real.cos (Real.sin d-Real.sin e))/2

include hb hm in
theorem simultaneous (hs : ADM.Slice.Distinct.Separated q₁ q₂)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ min T₁ T₂ → ∀ x ∈ K, ‖x‖ = 1 → ∀ y ∈ K, ‖y‖ = 1 →
      let D := sensor J R M w β ρ j g m n k L h t
      let v := pre J R a ρ j p₁ h x
      let z := pre J R a ρ j p₂ h y
      let d := pointer u a γ₁ j t
      let e := pointer u a γ₂ j t
      D ∈ unitary Device ∧ ‖pair v z 1‖ = 1 ∧ ‖pair v z (-1)‖ = 1 ∧
      ⟪pair v z 1,pair v z (-1)⟫_ℂ = 0 ∧ coherence 1 v z = 1 ∧
      |yes D v-Regraph.response d| < δ ∧ |yes D z-Regraph.response e| < δ ∧
      |coherence D v z - visibilityLaw d e| < δ := by
  let η := min (δ/100) (1/4)
  have he : 0 < η := by unfold η;positivity
  have hd : η ≤ δ/100 := min_le_left _ _
  have hm' : η < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [records q₁ w hb β ρ J R hm g m hK he,
    records q₂ w hb β ρ J R hm g m hK he] with n h₁ h₂
  filter_upwards [cheap (budget M (period m) n) 1 he] with k hk
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄,separate_input (w:=w) (β:=β) (ρ:=ρ) (J:=J) (R:=R) q₁ q₂ hb hs hK he]
    with h h₅ h₆ h₇ t ht x hx hx' y hy hy'
  obtain ⟨ha,ha'⟩ := h₅ t (le_min_iff.mp ht).1 x hx hx'
  obtain ⟨hb,hb'⟩ := h₆ t (le_min_iff.mp ht).2 y hy hy'
  have hC := controls_cost J R M w β ρ j (Regraph.quadrature g m) (period m) (-(1/4)) n L h t hk.1
  have hu := ((pre J R a ρ j p₁ h).norm_map x).trans hx'
  have hv := ((pre J R a ρ j p₂ h).norm_map y).trans hy'
  obtain ⟨hz,hz',ht'⟩ := hC.eraser hu hv (h₇ _ hx hx' _ hy hy') hm' ha' hb'
  have hc : budget M (period m) n/k < η :=
    lt_of_le_of_lt (le_abs_self _) (by simpa only [mul_one] using hk.2)
  refine ⟨hC.unit,hz,hz',pair_orthogonal hu hv,untouched hu hv hz,?_,?_,?_⟩
  · have hq := ask_cost J R M w β ρ j (Regraph.quadrature g m) (period m) (-(1/4)) n L h t hk.1
      (pre J R a ρ j p₁ h x)
    rw [hu,one_pow,mul_one] at hq
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hq.trans_lt hc) ha).trans_le
      (by linarith only [hd,hδ]))
  · have hq := ask_cost J R M w β ρ j (Regraph.quadrature g m) (period m) (-(1/4)) n L h t hk.1
      (pre J R a ρ j p₂ h y)
    rw [hv,one_pow,mul_one] at hq
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hq.trans_lt hc) hb).trans_le
      (by linarith only [hd,hδ]))
  · exact ht'.trans_lt (by linarith only [hc,hd,hδ])

#print axioms simultaneous
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
