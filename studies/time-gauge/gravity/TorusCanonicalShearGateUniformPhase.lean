import TorusCanonicalShearGateRecoil

/-! # One physical pulse and one shear analyzer throughout the window -/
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

variable {A B : Wire} {b : ℝ → Surface.Trial}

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

open Counter (Ray Mirrored rise)
variable (r : Mirrored u a j p T ε₁ ε₂ γ₁ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
  (g : Valid U) (m : Mark)

include r hb hm in
theorem response_on (hK : IsCompact K) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, d ≤ |t| → |t| ≤ T → ∀ x ∈ K, ‖x‖ = 1 →
      Recoil (sensor J R M w β ρ j g m n k L h t) j
        (pre J R a ρ j p h x) (rise u a j p * |t|) := by
  have he : 0 < rise u a j p * d / 64 := div_pos (mul_pos r.rate hd) (by norm_num)
  filter_upwards [reflected_phases r w hb β ρ J R hm g m hK he] with n hn
  filter_upwards [hn] with k hk
  filter_upwards [hk] with L hL
  filter_upwards [hL,opposite_input (w:=w) (β:=β) (ρ:=ρ) (J:=J) (R:=R) r hb hK he]
    with h hh he' t ht ht' x hx hx'
  exact Resolved.recoil (mirror_switch _ _ _ _ _ _ _ _) rfl (hh t ht' x hx hx')
    (he' x hx hx') (r.positive.bound w ht') (r.reflected.bound w ht') (r.gap t ht') he
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht r.rate.le) (by norm_num))

/-- Neither the gate nor the final interferometer depends on p. Even though the
limit is for fixed nonzero p, it is uniform in the unknown sampling time. -/
theorem every_kick (s : ℝ) {c : ℝ} (hc : c ≠ 0) (j : Fin 5) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧
    ∃ (M : ℕ → Marks), Tendsto M atTop atTop ∧
    ∀ᶠ p : ℝ in 𝓝[≠] 0, ∃ (T ε₁ ε₂ : ℝ) (γ₁ γ₂ : ℝ → TorusAtlas.State),
      Mirrored u a j p T ε₁ ε₂ γ₁ γ₂ ∧ 0 < T ∧ 0 < rise u a j p ∧
      ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (R : ℕ)
        {U : Datum} (g : Valid U) (m : Mark) (d : ℝ), 0 < d →
        ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
          ∀ t : ℝ, d ≤ |t| → |t| ≤ T →
          Recoil (sensor Fock.six R M w β ρ j g m n k L h t) j
            (blank R a ρ j p h) (rise u a j p * |t|) := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w,hb⟩ := valid_window u
  obtain ⟨M,hm⟩ := exists_seq_tendsto (atTop : Filter Marks)
  refine ⟨u,a,w,hb,M,hm,?_⟩
  filter_upwards [Counter.mirrored w j] with p hp
  obtain ⟨T,ε₁,ε₂,γ₁,γ₂,r⟩ := hp
  refine ⟨T,ε₁,ε₂,γ₁,γ₂,r,r.positive.duration,r.rate,?_⟩
  intro β ρ R U g m d hd
  filter_upwards [response_on r w hb β ρ Fock.six R hm g m
    (isCompact_singleton (x:=Fock.embed Fock.ground)) hd] with n hn
  filter_upwards [hn] with k hk
  filter_upwards [hk] with L hL
  filter_upwards [hL] with h hh t ht ht'
  exact hh t ht ht' _ (mem_singleton _) Fock.ground_norm

#print axioms response_on
#print axioms every_kick
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
