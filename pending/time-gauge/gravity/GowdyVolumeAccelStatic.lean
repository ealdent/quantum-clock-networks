import GowdyVolumeAccelSigns
import GowdyVolumeAccelLattice

/-! # Static commutator on the normalized constant wave

The one-site second-field pulse tests the commutator on the constant
wave. Its matrix element is independent of area, so the same value
detects the static component at the negative end of log area.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor Filter Real
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {B : Model E}

theorem static_detect (S : Expansion B) (w : E) (q : E →L[ℂ] ℂ) {z : ℂ}
    (h : ∀ t, q (B.P t (B.C t w)) = z) :
    q (S.drift (S.base w)) = z := by
  have hc : Continuous (fun T : E →L[ℂ] E => q (S.drift (T w))) :=
    q.continuous.comp (S.drift.continuous.comp (continuous_id.clm_apply continuous_const))
  have hl := (hc.tendsto _).comp S.limit
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun t => by
    change z = q (S.drift (B.C t w))
    rw [← S.drift_eq t,h]))

theorem drift_zero (S : Expansion B) {x : E} (hx : S.drift x = 0) :
    mean S.initial x = 0 := by
  have h : ⟪x,S.drift (S.base x)⟫_ℂ = ⟪S.drift x,S.base x⟫_ℂ :=
    (S.drift_sa.isSymmetric _ _).symm
  rw [mean,Expansion.initial,bracket_apply,hx,map_zero,sub_zero,inner_smul_right,h,
    hx,inner_zero_left,mul_zero,Complex.zero_re]

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "B₀" => physical A
local notation "S" => physicalExpansion A
local notation "v" => ready N m δ η hbar

theorem static_pulse (hN : 2 ≤ N) (hm : 3 ≤ m) (δ η hbar : ℝ) :
    (((physicalExpansion (lattice N m δ η hbar)).drift
      ((physicalExpansion (lattice N m δ η hbar)).base (flat N m δ η hbar)) : Space N m)
      (pulse N m)) =
      -Complex.I * (transfer δ hbar : ℂ) * ((2 * N * η ^ 2 : ℝ) : ℂ) := by
  let A' := lattice N m δ η hbar
  let q := (EuclideanSpace.proj (𝕜 := ℂ) (pulse N m)).comp (fixed A').subtypeL
  exact static_detect (physicalExpansion A') (flat N m δ η hbar) q
    (pulse_transfer hN hm δ η hbar)

theorem ready_static_PC (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) :
    (S).drift ((S).base v) ≠ 0 := by
  intro h
  have he := congrArg (fun x => (‖flat N m δ η hbar‖ : ℂ) • x) h
  dsimp only at he
  rw [← map_smul,← map_smul,ready,unitVector_smul,smul_zero] at he
  have hp := static_pulse hN hm δ η hbar
  rw [he] at hp
  have hi : 0 < 2 * (N:ℝ) * η^2 := by have := NeZero.pos N; positivity
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (transfer_pos hδ hℏ).ne'))
    (Complex.ofReal_ne_zero.mpr hi.ne')) hp.symm

theorem ready_static_sign (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) {s : ℝ} (hs : s^2 = 1) :
    ∃ u : fixed A, ‖u‖ = 1 ∧ ∀ᶠ b in atBot, 0 < s * mean (numerator B₀ b) u := by
  have hv : (S).drift v = 0 := ready_P N m δ η hbar 0
  apply initial_signs S (drift_zero S hv) _ hs
  rw [Expansion.initial,bracket_apply,hv,map_zero,sub_zero]
  exact smul_ne_zero Complex.I_ne_zero (ready_static_PC hN hm hδ hη hℏ)

#print axioms static_detect
#print axioms drift_zero
#print axioms static_pulse
#print axioms ready_static_PC
#print axioms ready_static_sign
end ADM.Gowdy.VolumeAccel
