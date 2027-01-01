import TorusShearUniformSchedule
import TorusShearUniformBernoulli

/-! # Finite independent repetitions of the physical, unpostselected parity test -/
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
open Regraph (Datum Mark Valid period)
variable {U : Datum} {b v : ℝ}
open Trials
variable {D : ℝ → Synthesis.Device} {X : ℝ → ↥neutral} {τ e η P Q : ℝ} {N : ℕ}

/-- Both types of error are controlled, including after an additive
perturbation of at most η/32 to the binary outcome probability. -/
structure Reliable (η e P Q : ℝ) (N : ℕ) : Prop where
  positive : 0 < η
  first : P ∈ Icc (0:ℝ) 1
  second : Q ∈ Icc (0:ℝ) 1
  miss : ∀ q ∈ Icc (0:ℝ) 1, |q-P| ≤ η/32 →
    risk (binary q) (fun a : Record Bool N => ¬ detects η a) ≤ e
  alarm : ∀ q ∈ Icc (0:ℝ) 1, |q-Q| ≤ η/32 →
    risk (binary q) (fun a : Record Bool N => detects η a) ≤ e

theorem Reliable.exact_risks (r : Reliable η e P Q N) :
    risk (binary P) (fun a : Record Bool N => ¬ detects η a) ≤ e ∧
    risk (binary Q) (fun a : Record Bool N => detects η a) ≤ e := by
  have hh : 0 ≤ η/32 := div_nonneg r.positive.le (by norm_num)
  exact ⟨r.miss P r.first (by simpa using hh),r.alarm Q r.second (by simpa using hh)⟩

private theorem score_range {A : Synthesis.Device} (hA : A ∈ unitary Synthesis.Device)
    (j : Fin 5) {x : ↥neutral} (hx : ‖x‖ = 1) :
    Synthesis.score A (optic j) x ∈ Icc (0:ℝ) 1 := by
  have h := score_bound hA (plain_sim (mirror_unit j)).unit x
  rw [hx,one_pow] at h
  exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,(le_abs_self _).trans h⟩

theorem Calibrated.probabilities (q : Calibrated u a j Γ b d T δ D X)
    (hl : b ≤ |p|) (hp : |p| ≤ d) (ht : |t| ≤ T) :
    coherent (D t) j (X p) ∈ Icc (0:ℝ) 1 ∧
    ∀ z ∈ Icc (0:ℝ) 1, mixture (D t) j (X p) z ∈ Icc (0:ℝ) 1 := by
  have h := (q.run p hl hp t ht).1
  have hm := mixer_unit (mirror_unit j) (mirror_sq j)
  refine ⟨score_range h.gate _ ((Causal.apply_norm hm _).trans h.first),?_⟩
  intro z hz
  have h₁ := score_range h.gate j h.first
  have h₂ := score_range h.gate j h.second
  have hu := sub_nonneg.mpr hz.2
  exact ⟨add_nonneg (mul_nonneg hz.1 h₁.1) (mul_nonneg hu h₂.1),
    (add_le_add (mul_le_mul_of_nonneg_left h₁.2 hz.1)
      (mul_le_mul_of_nonneg_left h₂.2 hu)).trans_eq (by ring)⟩

/-- One threshold works with either sign of t or p. The product law holds
for fresh repetitions with the same unknown preparation and duration. -/
theorem Calibrated.samples (q : Calibrated u a j Γ b d T δ D X) (w : Window u a)
    (r : Band u a j b d T ε v Γ) (hτ : 0 < τ) (hδ : δ ≤ v*τ/64)
    (he : 0 < e) (hn : 0 < N) (hN : Real.log (4/e) ≤ 2*(N:ℝ)*(v*τ/16)^2)
    (hl : b ≤ |p|) (hp : |p| ≤ d) (ht₀ : τ ≤ |t|) (ht : |t| ≤ T) :
    Recoil (D t) j (X p) (rise u a j p*|t|) ∧
    ∀ z ∈ Icc (0:ℝ) 1, Reliable (v*τ) e (coherent (D t) j (X p))
      (mixture (D t) j (X p) z) N := by
  have hη := mul_pos r.speed hτ
  have hr := r.lower p hl hp
  have hs := mul_le_mul_of_nonneg_left ht₀ r.speed.le
  refine ⟨q.recoil w r hl hp (hδ.trans (div_le_div_of_nonneg_right hs (by norm_num))) ht,?_⟩
  obtain ⟨hc,hm⟩ := q.fringe hl hp ht
  obtain ⟨hu,hv⟩ := q.probabilities hl hp ht
  have hh := r.ticks p hl hp t 0 ht (by simpa using (r.rays p hp).duration.le)
  rw [r.toFan.dial_zero hp,sub_zero,sub_zero] at hh
  have hd := hs.trans ((mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans hh.1)
  have hgap : v*τ/4 - v*τ/64 ≤ |coherent (D t) j (X p) - 1/2| := by
    have ha := abs_sub_le (1/2:ℝ) (coherent (D t) j (X p)) (1/2 - dial u a j Γ p t/4)
    rw [sub_sub_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_sub_comm (1/2:ℝ)] at ha
    linarith only [hc,hd,hδ,ha]
  intro z hz
  exact ⟨hη,hu,hv z hz,fun _ hq hb => false_negative hq hη hgap hb he hn hN,
    fun _ hq hb => false_positive hq hη ((hm z hz).le.trans hδ) hb he hn hN⟩

/-- Matching dependence on the minimum time, minimum rise and confidence
for any randomized processing of these parity bits. The hard case is a
least-speed launch at the closest permitted time. -/
theorem Calibrated.necessary (q : Calibrated u a j Γ b d T δ D X)
    (r : Band u a j b d T ε v Γ) (hτ : 0 < τ) (hT : τ ≤ T) (hδ : δ ≤ v*τ/64) :
    ∃ p, b ≤ |p| ∧ |p| ≤ d ∧ ∀ z ∈ Icc (0:ℝ) 1,
      ∀ e : ℝ, 0 < e → e ≤ 1/4 →
      ∀ N : ℕ, ∀ dec : Record Bool N → ℝ, (∀ a, dec a ∈ Icc (0:ℝ) 1) →
      1-e ≤ acceptance (coherent (D τ) j (X p)) dec →
      acceptance (mixture (D τ) j (X p) z) dec ≤ e →
      Real.log (1/e) ≤ 16*(N:ℝ)*(v*τ)^2 := by
  obtain ⟨p,hl,hp,heq⟩ := r.attained
  refine ⟨p,hl,hp,?_⟩
  intro z hz e he hf N dec hdec hc hm
  have ht := (abs_of_pos hτ).le.trans hT
  have h := r.ticks p hl hp τ 0 ht (by simpa using (r.rays p hp).duration.le)
  rw [r.toFan.dial_zero hp,sub_zero,sub_zero,abs_of_pos hτ,heq] at h
  obtain ⟨h₁,h₂⟩ := q.fringe hl hp ht
  have hz' := h₂ z hz
  have hd : v*τ ≤ 1 := h.1.trans (Real.abs_sin_le_one _)
  refine binary_lower (q.probabilities hl hp ht).1
    (hz'.le.trans (by linarith only [hd,hδ])) ?_ he hf dec hdec hc hm
  let F := 1/2 - dial u a j Γ p τ/4
  have ha := abs_sub_le (coherent (D τ) j (X p)) F (1/2)
  have hb := abs_sub_le (coherent (D τ) j (X p)) (1/2) (mixture (D τ) j (X p) z)
  have hu : |F-1/2| = |dial u a j Γ p τ|/4 := by
    rw [show F-1/2 = -(dial u a j Γ p τ/4) by unfold F;ring,abs_neg,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<4)]
  rw [hu] at ha
  rw [abs_sub_comm (1/2:ℝ)] at hb
  change |coherent (D τ) j (X p) - F| < δ at h₁
  linarith only [ha,hb,h₁,hz',hδ,h.2,mul_pos r.speed hτ]

#print axioms Reliable.exact_risks
#print axioms Calibrated.probabilities
#print axioms Calibrated.samples
#print axioms Calibrated.necessary
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
