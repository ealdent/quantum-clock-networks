import TorusCanonicalTriggerTiming
/-! # One explicit clock cost and mesh for all origins and bounded signals -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

/-- At most k monitoring tapes per window for a tape length of n chips. -/
def ticks (R : Protocol P L Y) (h : ℝ) := Nat.sqrt (Nat.sqrt (R.steps h))

def spacing (a : ℝ) (k : ℕ) := 2*a/(k:ℝ)

theorem ticks_large (R : Protocol P L Y) : Tendsto (ticks R) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun i => ?_
  filter_upwards [R.grows.eventually (eventually_ge_atTop ((i^2)^2))] with h hh
  exact Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hh)

theorem ticks_four (R : Protocol P L Y) (h : ℝ) : (ticks R h)^4 ≤ R.steps h := by
  rw [show 4 = 2*2 by decide,pow_mul]
  exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (le_refl (ticks R h)))

theorem spacing_small (R : Protocol P L Y) :
    Tendsto (fun h => spacing a (ticks R h)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (ticks_large R))

def constant (L : ArrayClock p b s c a) : ℝ := 492 + 4/(L.margin (2*a))^2

theorem cost_bound (R : Protocol P L Y) (h : ℝ) (ha : 0 < a)
    (hk : 0 < k) (hn : k^4 ≤ R.steps h) :
    6 * budget R h k + 4*k*risk R h (spacing a k) ≤ constant L / k := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have hk₄ : (k:ℝ)^4 ≤ (R.steps h:ℝ) := by exact_mod_cast hn
  have hn' : 0 < R.steps h := lt_of_lt_of_le (by positivity) hn
  have hr := L.margin_pos (show 0 < 2*a by positivity)
  have hb : 6 * budget R h k ≤ 492 / (k:ℝ) := by
    have hlow : (k:ℝ)^2 ≤ (R.steps h:ℝ) :=
      (pow_le_pow_right₀ hk₁ (show 2 ≤ 4 by decide)).trans hk₄
    have hl : R.loss h ≤ 41 / (k:ℝ)^2 :=
      (R.loss_bound h hn').trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (show 0 ≤ (k:ℝ)+1 by positivity))
      (show (0:ℝ) ≤ 6 by norm_num)).trans ?_
    field_simp
    linarith only [hk₁]
  have hq : 4*k*risk R h (spacing a k) ≤ (4 / L.margin (2*a)^2) / k := by
    have he : L.margin (spacing a k) = L.margin (2*a) / k := by
      unfold spacing ArrayClock.margin
      ring
    rw [risk,he]
    have ht := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
      (show 0 < (k:ℝ)^4 * (L.margin (2*a) / k)^2 by positivity)
      (mul_le_mul_of_nonneg_right hk₄ (sq_nonneg _))
    refine le_trans (mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*(k:ℝ) by positivity)) ?_
    exact le_of_eq (by field_simp)
  exact (add_le_add hb hq).trans_eq (by rw [constant,add_div])

theorem cost_small (R : Protocol P L Y) :
    Tendsto (fun h => constant L / (ticks R h:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (ticks_large R))

#print axioms ticks_large
#print axioms ticks_four
#print axioms spacing_small
#print axioms cost_bound
#print axioms cost_small

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
