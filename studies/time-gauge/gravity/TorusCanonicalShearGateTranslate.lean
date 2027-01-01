import TorusCanonicalShearGateSpectrum

/-! # A spectral clock displacement using actual energy differences -/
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


theorem kick_eigen (B : WaveOp) {d : ℝ} {x : Fock.Space}
    (hv : B x = (d:ℂ) • x) (l : ℝ) :
    kick l B x = phase (d*l) • x := by
  let f (r : ℝ) := phase (-d*r) • kick r B x
  have df (r : ℝ) : HasDerivAt f 0 r := by
    have hd : HasDerivAt (fun t : ℝ => phase (-d*t))
        (phase (-d*r) * ((↑(-d):ℂ)*Complex.I)) r := by
      simpa only [mul_one] using
        (((hasDerivAt_id' r).const_mul (-d)).ofReal_comp.mul_const Complex.I).cexp
    have ht := hd.smul (Kick.tangent B x r)
    rw [← ContinuousLinearMap.mul_apply B (kick r B),
      kick_intertwine r (show B * B = B * B from rfl),ContinuousLinearMap.mul_apply,
      Complex.ofReal_neg,hv,map_smul] at ht
    convert ht using 1
    module
  have he := is_const_of_deriv_eq_zero (f:=f) (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) l 0
  dsimp only [f] at he
  rw [mul_zero,phase_zero,one_smul,kick_zero,ContinuousLinearMap.one_apply] at he
  simpa only [smul_smul,← phase_add,neg_mul,add_neg_cancel,phase_zero,one_smul] using
    congrArg ((phase (d*l)) • ·) he

theorem kick_number (L : Marks) (t : ℝ) (x : Fock.Space) :
    kick (-t) (number L) (carrierCut L x) = Fock.flow t (carrierCut L x) := by
  rw [carrierCut_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun μ hm => ?_
  rw [map_smul,map_smul,kick_eigen _ (number_basis hm),flow_wave]

theorem number_compact (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ L : Marks in atTop, ∀ x ∈ K, ∀ t : ℝ,
      ‖kick (-t) (number L) x - Fock.flow t x‖ < δ := by
  filter_upwards [carrierCut_compact hK (half_pos hδ)] with L hL x hx t
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (kick (-t) (number L) (carrierCut L x)) _).trans_lt ?_
  rw [← map_sub,ADM.Slice.kick_norm _ (number_sa L),norm_sub_rev x,kick_number,
    ← map_sub,Surface.free_norm]
  exact (add_lt_add (hL x hx) (hL x hx)).trans_eq (add_halves δ)

def advance (J : Reserve E) (R : ℕ) (M L : Marks) (Y : End) (l : ℝ) : End :=
  kick (-l) (jointOp J R L Y (number M))

theorem advance_unit (J : Reserve E) (R : ℕ) (M L : Marks) {Y : End}
    (hy : IsSelfAdjoint Y) (l : ℝ) : advance J R M L Y l ∈ unitary End :=
  kick_unitary _ (jointOp_sa hy (number_sa M))

theorem Response.translates (f : Response J R a ρ j p T Y d) (C : ℝ)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ M : Marks in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C →
      ‖advance J R M L (Y h t) l (pre J R a ρ j p h x) -
        pre J R a ρ j p h (Fock.flow (l*d t) x)‖ < δ := by
  filter_upwards [number_compact hK (half_pos hδ)] with M hM
  filter_upwards [f.transfer (number_sa M) C hK (half_pos hδ)] with L hL
  filter_upwards [hL] with h hh t ht x hx l hl
  have hs := hh t ht x hx (-l) (by rwa [abs_neg])
  rw [neg_mul] at hs
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (pre J R a ρ j p h (kick (-(l*d t)) (number M) x)) _).trans_lt ?_
  rw [← map_sub (pre J R a ρ j p h),LinearIsometry.norm_map]
  exact (add_lt_add hs (hM x hx _)).trans_eq (add_halves δ)

#print axioms number_compact
#print axioms Response.translates
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
