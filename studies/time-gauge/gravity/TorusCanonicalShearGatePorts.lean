import TorusCanonicalShearGateCompare

/-! # Both detector ports, including the outgoing vectors -/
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


private theorem join_bound {X Y X' Y' : ↥neutral} (bit : Bool)
    (hx : ‖X - X'‖ < δ) (hy : ‖Y - Y'‖ < δ) :
    ‖(1/2:ℂ) • (X - ADM.Slice.GraphFlux.arm bit • Y) -
      (1/2:ℂ) • (X' - ADM.Slice.GraphFlux.arm bit • Y')‖ < δ := by
  have hz : ‖ADM.Slice.GraphFlux.arm bit‖ = 1 := by
    cases bit <;> simp [ADM.Slice.GraphFlux.arm]
  rw [← smul_sub,show X - ADM.Slice.GraphFlux.arm bit • Y -
    (X' - ADM.Slice.GraphFlux.arm bit • Y') =
    (X - X') - ADM.Slice.GraphFlux.arm bit • (Y - Y') by rw [smul_sub]; abel,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num))
  rw [norm_smul,hz,one_mul]
  linarith

theorem Compares.ports (f : Compares J R a ρ j p T A B b r)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ∀ bit : Bool,
      ‖output A B n L h t bit (pre J R a ρ j p h x) -
        pre J R a ρ j p h ((b t).target (r t) bit x)‖ < δ := by
  filter_upwards [(f.test.chain f.ref).limit hK hδ,
    (f.ref.chain f.test).limit hK hδ] with n h₁ h₂
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄] with h hh hk t ht x hx bit
  rw [output_eq,(b t).target_eq]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
  rw [← Complex.coe_smul (1/2:ℝ),Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,map_smul,map_sub,map_smul]
  exact join_bound bit (hh t ht x hx) (hk t ht x hx)

theorem Compares.born (f : Compares J R a ρ j p T A B b r)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ∀ bit : Bool,
      |ev (pre J R a ρ j p h x) (question A B n L h t (if bit then 1 else 0)) -
        ‖(b t).target (r t) bit x‖^2| < δ := by
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let C := |D|+1
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [f.ports hK (div_pos hδ (show 0 < 2*C by positivity))] with n hn
  filter_upwards [hn] with L hL
  filter_upwards [hL] with h hh t ht x hx bit
  have hxc : ‖x‖ ≤ C := (hD x hx).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
  have h₁ : ‖output A B n L h t bit (pre J R a ρ j p h x)‖ ≤ C :=
    (arm_contract (f.test.gate n L h t) (f.ref.gate n L h t) Complex.norm_I _ _).trans
      (((pre J R a ρ j p h).norm_map x).le.trans hxc)
  have h₂ : ‖pre J R a ρ j p h ((b t).target (r t) bit x)‖ ≤ C := by
    rw [LinearIsometry.norm_map]
    refine le_trans ?_ hxc
    cases bit <;> nlinarith only [(b t).target_complete (r t) x,norm_nonneg x,
      sq_nonneg ‖(b t).target (r t) true x‖,sq_nonneg ‖(b t).target (r t) false x‖]
  rw [born_question,← (pre J R a ρ j p h).norm_map ((b t).target (r t) bit x),
    sq_sub_sq,abs_mul,mul_comm,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul (abs_norm_sub_norm_le _ _)
      ((add_le_add h₁ h₂).trans_eq (two_mul C).symm)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < 2 * C)).mp (hh t ht x hx bit))

theorem Compares.yes (f : Compares J R a ρ j p T A B b r)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      |ev (pre J R a ρ j p h x) (question A B n L h t 1) -
        chance (b t).admissible x (b t).index (b t).test.T (b t).test.F (r t)| < δ := by
  filter_upwards [f.born hK hδ] with n hn
  filter_upwards [hn] with L hL
  filter_upwards [hL] with h hh t ht x hx
  rw [← (b t).yes]
  exact hh t ht x hx true

#print axioms Compares.ports
#print axioms Compares.born
#print axioms Compares.yes
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
