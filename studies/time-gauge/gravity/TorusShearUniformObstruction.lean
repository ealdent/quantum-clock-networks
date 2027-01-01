import TorusShearUniformOrientation
import TorusShearUniformPower

/-! # No independent finite-outcome measurement avoids the small-kick cost -/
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
open Synthesis
open Pair.Sample (ev ev_eq IsPOVM Positive ev_one)
open Trials (Record)
variable {l N : ℕ} {F : Fin l → End} {x : ↥neutral} {e : ℝ}

private theorem root_bound {A : End} (hA : Positive A) (x y : ↥neutral) :
    ev x A + ev y A - ev (x-y) A ≤ 2 * Real.sqrt (ev x A) * Real.sqrt (ev y A) := by
  let L := ev x A + ev y A - ev (x-y) A
  have H (t : ℝ) : 0 ≤ ev x A*(t*t) + (-L)*t + ev y A := by
    refine (hA ((t:ℂ) • x - y)).trans_eq ?_
    simp only [L,ev_eq,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have h := discrim_le_zero H
  rw [discrim,neg_sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (hA x),Real.sq_sqrt (hA y)]
  change L^2 ≤ _
  linarith only [h]

private theorem midpoint_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x + Real.sqrt y)/2 ≤ Real.sqrt ((x+y)/2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (Real.sqrt x-Real.sqrt y),Real.sq_sqrt hx,Real.sq_sqrt hy]

private theorem point_bound (j : Fin 5) (x : ↥neutral) (hF : IsPOVM F) (i : Fin l) :
    3*phaseLaw j x F i + phaseLaw j (mirror j x) F i -
      ev (mixer (mirror j) x - mixer (mirror j) (mirror j x)) (F i) ≤
    4 * (Real.sqrt (phaseLaw j x F i) * Real.sqrt (splitLaw j x F i)) := by
  unfold phaseLaw splitLaw
  rw [← random_orientation]
  let y := mixer (mirror j) x
  let z := mixer (mirror j) (mirror j x)
  have h := mul_le_mul_of_nonneg_left (midpoint_bound (hF.positive i y) (hF.positive i z))
    (Real.sqrt_nonneg (ev y (F i)))
  change 3*ev y (F i) + ev z (F i) - ev (y-z) (F i) ≤ 4 *
    (Real.sqrt (ev y (F i)) * Real.sqrt ((ev y (F i)+ev z (F i))/2))
  linarith only [h,root_bound (hF.positive i) y z,Real.sq_sqrt (hF.positive i y)]

private theorem total_ev (hF : IsPOVM F) (x : ↥neutral) :
    ∑ i, ev x (F i) = ‖x‖^2 := by rw [← map_sum,hF.total,ev_one]

theorem phase_total (j : Fin 5) (hx : ‖x‖ = 1) (hF : IsPOVM F) :
    ∑ i, phaseLaw j x F i = 1 := by
  unfold phaseLaw
  rw [total_ev hF,Causal.apply_norm (mixer_unit (mirror_unit j) (mirror_sq j)),hx,one_pow]

theorem split_total (j : Fin 5) (hx : ‖x‖ = 1) (hF : IsPOVM F) :
    ∑ i, splitLaw j x F i = 1 := by
  unfold splitLaw
  rw [← Finset.sum_div,Finset.sum_add_distrib,total_ev hF,total_ev hF,
    Causal.apply_norm (mirror_unit j),hx,one_pow,add_self_div_two]

theorem phase_affinity (j : Fin 5) (hx : ‖x‖ = 1) (hF : IsPOVM F) :
    1 - ‖x - mirror j x‖^2/4 ≤ affinity (phaseLaw j x F) (splitLaw j x F) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => point_bound j x hF i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    phase_total j hx hF,phase_total j ((Causal.apply_norm (mirror_unit j) x).trans hx) hF,
    total_ev hF,← map_sub,Causal.apply_norm (mixer_unit (mirror_unit j) (mirror_sq j)),
    ← Finset.mul_sum] at h
  unfold affinity
  linarith only [h]

/-- All finite POVMs on one copy, repeated on fresh independent copies,
and arbitrary randomized processing of the ordered results. -/
theorem finite_power (j : Fin 5) (hx : ‖x‖ = 1) (hF : IsPOVM F)
    (he : 0 ≤ e) (hf : e < 1/2) (D : Record (Fin l) N → ℝ) (hD : ∀ i, D i ∈ Icc (0:ℝ) 1)
    (h₁ : 1-e ≤ ∑ i, Trials.weight (phaseLaw j x F) i * D i)
    (h₂ : ∑ i, Trials.weight (splitLaw j x F) i * D i ≤ e) :
    2*(1-2*e)^2 ≤ (N:ℝ)*‖x - mirror j x‖^2 := by
  have hP (i) : 0 ≤ phaseLaw j x F i := hF.positive i _
  have hQ (i) : 0 ≤ splitLaw j x F i :=
    div_nonneg (add_nonneg (hF.positive i _) (hF.positive i _)) (by norm_num)
  have h := affinity_power hP hQ (phase_total j hx hF) (split_total j hx hF) he hf D hD h₁ h₂
  let A := affinity (phaseLaw j x F) (splitLaw j x F)
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hb := one_add_mul_le_pow (show -2 ≤ A-1 by linarith only [ha]) N
  rw [add_sub_cancel] at hb
  have hu : 1 - ‖x-mirror j x‖^2/4 ≤ A := phase_affinity j hx hF
  change (A^N)^2 ≤ _ at h
  linarith only [h,hb,sq_nonneg (A^N - 1),mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)]

#print axioms phase_total
#print axioms split_total
#print axioms phase_affinity
#print axioms finite_power
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
