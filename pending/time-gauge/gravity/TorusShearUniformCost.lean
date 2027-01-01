import TorusShearUniformGram
import TorusShearUniformObstruction

/-! # A small-kick obstruction for every finite repeated measurement -/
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
open Synthesis (mirror mirror_switch)
open Pair.Sample (IsPOVM)
open Trials (Record)
open AntiWick.Infinite (vacuum)
open MeasureTheory

/-- Width-dependent Gaussian term plus the ADM.Slice.Kick.price of clipping. -/
def scaleCost (a : ℝ) (ρ : TorusQuantum.Width) (h : ℝ) :=
  1 / (Real.sqrt 2 * ρ.val) * ‖ADM.Slice.Kick.basisWave 1‖ + h*ADM.Slice.Kick.price a ρ

private theorem tangent_bound (r : ℝ) : ‖ADM.Slice.Kick.tangent r‖ ≤ 1*‖ADM.Slice.Kick.basisWave 1‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ADM.Slice.Kick.tangent_ae r,ADM.Slice.Kick.basisWave_ae 1] with z ht hb
  rw [ht,hb,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,ADM.Gowdy.Weyl.phase_norm,
    one_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (ADM.Quantum.Sharp.gauss_pos z),pow_one,one_mul]

private theorem pulse_radius (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) (p : ℝ) :
    ‖ADM.Slice.Kick.pulse a ρ j h p vacuum - vacuum‖ * Real.sqrt h ≤ |p| * scaleCost a ρ h := by
  have hr := ρ.property
  have hf : 0 < ADM.Slice.Kick.frequency ρ h := by unfold ADM.Slice.Kick.frequency;positivity
  have hg (r : ℝ) : ‖ADM.Slice.Kick.variation ρ j h r‖ ≤ ADM.Slice.Kick.frequency ρ h * ‖ADM.Slice.Kick.basisWave 1‖ := by
    rw [ADM.Slice.Kick.variation,LinearIsometry.norm_map,norm_smul,Real.norm_eq_abs,abs_of_pos hf]
    exact mul_le_mul_of_nonneg_left (by simpa using tangent_bound (r*ADM.Slice.Kick.frequency ρ h)) hf.le
  have h₁ := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (ADM.Slice.Kick.packet_deriv ρ j h r).hasDerivWithinAt) (fun r _ => hg r)
    (Set.mem_univ 0) (Set.mem_univ p)
  rw [ADM.Slice.Kick.packet_zero,sub_zero,Real.norm_eq_abs] at h₁
  have h₂ := ADM.Slice.Kick.pulse_close ha ρ j hh p
  rw [norm_sub_rev] at h₂
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h₁)
  refine (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg h)).trans_eq ?_
  have he : ADM.Slice.Kick.frequency ρ h * Real.sqrt h = 1 / (Real.sqrt 2 * ρ.val) := by
    rw [ADM.Slice.Kick.frequency,← div_div,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']
  calc
    _ = |p| * ((ADM.Slice.Kick.frequency ρ h * Real.sqrt h) * ‖ADM.Slice.Kick.basisWave 1‖ +
        (Real.sqrt h)^2 * ADM.Slice.Kick.price a ρ) := by ring
    _ = _ := by rw [he,Real.sq_sqrt hh.le,scaleCost]

theorem arm_distance (J : Reserve E) (R : ℕ) (ha : 0 < a) (ρ : TorusQuantum.Width)
    (j : Fin 5) (hh : 0 < h) (p : ℝ) {x : Fock.Space} (hx : ‖x‖ = 1) :
    let y := pre J R a ρ j p h x
    ‖y - mirror j y‖ * Real.sqrt h ≤ 2 * |p| * scaleCost a ρ h := by
  dsimp only
  rw [mirror_switch,launch_distance J R _ _ _ _ _ _ hx]
  have h₁ := pulse_radius ha ρ j hh p
  have h₂ := pulse_radius ha ρ j hh (-p)
  rw [abs_neg,norm_sub_rev] at h₂
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ vacuum _)
    (Real.sqrt_nonneg h)).trans ?_
  rw [add_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The lower bound holds simultaneously for every unit radiation state and
every finite POVM, even if a different measurement is selected for each p. -/
theorem kick_cost (J : Reserve E) (R : ℕ) (ha : 0 < a) (ρ : TorusQuantum.Width)
    (j : Fin 5) (hh : 0 < h) (p : ℝ) {x : Fock.Space} (hx : ‖x‖ = 1)
    {l N : ℕ} {F : Fin l → End} (hF : IsPOVM F) {e : ℝ} (he : 0 ≤ e) (hf : e < 1/2)
    (D : Record (Fin l) N → ℝ) (hD : ∀ i, D i ∈ Icc (0:ℝ) 1)
    (h₁ : 1-e ≤ ∑ i, Trials.weight (phaseLaw j (pre J R a ρ j p h x) F) i * D i)
    (h₂ : ∑ i, Trials.weight (splitLaw j (pre J R a ρ j p h x) F) i * D i ≤ e) :
    h*(1-2*e)^2 ≤ 2*(N:ℝ)*p^2*(scaleCost a ρ h)^2 := by
  have hi := finite_power j (((pre J R a ρ j p h).norm_map x).trans hx) hF he hf D hD h₁ h₂
  have hj := pow_le_pow_left₀ (by positivity) (arm_distance J R ha ρ j hh p hx) 2
  rw [mul_pow,Real.sq_sqrt hh.le,mul_pow,mul_pow,sq_abs] at hj
  linarith only [mul_le_mul_of_nonneg_left hi hh.le,
    mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg N)]

/-- No fixed h and finite number of repetitions tolerates every nonzero
kick in a neighborhood of zero with confidence strictly above one half. -/
theorem no_punctured_band (J : Reserve E) (R : ℕ) (ha : 0 < a) (ρ : TorusQuantum.Width)
    (j : Fin 5) (hh : 0 < h) (N : ℕ) {e : ℝ} (he : 0 ≤ e) (hf : e < 1/2) :
    ∀ᶠ p : ℝ in 𝓝[≠] 0, ∀ x : Fock.Space, ‖x‖ = 1 →
      ∀ l : ℕ, ∀ F : Fin l → End, IsPOVM F →
      ∀ D : Record (Fin l) N → ℝ, (∀ i, D i ∈ Icc (0:ℝ) 1) →
      let y := pre J R a ρ j p h x
      (∑ i, Trials.weight (phaseLaw j y F) i * D i) < 1-e ∨
        e < ∑ i, Trials.weight (splitLaw j y F) i * D i := by
  let B := fun p : ℝ => 2*(N:ℝ)*p^2*(scaleCost a ρ h)^2
  have ht : 0 < h*(1-2*e)^2 :=
    mul_pos hh (sq_pos_of_pos (by linarith only [hf]))
  have hc : Continuous B := by unfold B;fun_prop
  have hu := (hc.tendsto 0).eventually (gt_mem_nhds
    (show B 0 < h*(1-2*e)^2 by simpa [B] using ht))
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with p hp x hx l F hF D hD
  dsimp only
  by_contra! hbad
  exact (not_le.mpr hp) (kick_cost J R ha ρ j hh p hx hF he hf D hD hbad.1 hbad.2)

#print axioms arm_distance
#print axioms kick_cost
#print axioms no_punctured_band
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
