import TorusCanonicalSuccessiveImpact
import TorusCanonicalSuccessiveBins
/-! # Reading the disturbance in the second port alone -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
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
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open ADM.Slice.LocalAction.Torus (chord)

def bright : Set (Fin 2 × Fin 2) := {i | i.2 = 0}

theorem bright_eq (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) :
    flags q d y s c r t l v x bright = marginal q d y s c r t l v x := by
  simp [flags,marginal,bright,Fin.sum_univ_two]

theorem rotor_idle (P : Apparatus ρ w D) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) : rotor P n q d y h 0 = 1 := by
  simp only [rotor,Apparatus.fixedKick,neg_zero,ADM.Slice.GroupLaw.kick_zero,mul_one]

theorem no_first_test (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot)
    (y : X) (h : ℝ) (u : R.Tape h) :
    stage R n q d y h 0 (u,0) = Cascade.W (R.kraus h) u ∧
    stage R n q d y h 0 (u,1) = 0 := by
  have hf : fork (1:End) 0 = 1 := by
    ext1 x
    rw [fork_plus,ContinuousLinearMap.one_apply,← two_smul ℂ x,smul_smul]
    norm_num
  have hg : fork (1:End) 1 = 0 := by
    ext1 x
    rw [fork_minus,ContinuousLinearMap.one_apply,sub_self,smul_zero];rfl
  simp only [stage,rotor_idle,hf,hg,one_mul,zero_mul,and_self]

/-- A paired intervention can be in the chosen patch with an arbitrarily
short positive gap. Compare with a control that still prints *both* tapes. -/
theorem intervention (L : ArrayClock p b s c a) (d : Slot)
    (ha : 0 < a) (hc : c ≠ 0) {radius τ : ℝ} (hr : 0 < radius) (ht : 0 < τ)
    (hK : IsCompact K) :
    ∃ (y : X) (σ : ℝ) (_ : 0 < σ) (q : Profile σ) (r t : Reading a) (l v : ℝ),
      SilentShift L.scan y ∧ ‖y‖ < radius ∧ σ + σ < chord 0 y ∧
      r.val = 0 ∧ 0 < t.val ∧ t.val < τ ∧
      ∀ x ∈ K, ‖x‖ = 1 →
        flags q d y s c r t l v x bright = 1/2 ∧
        3/4 < flags q d y s c r t 0 v x bright := by
  obtain ⟨y,hy,hsize,σ,hσ,hσ',hg⟩ := patch L hr
  let q := Smear.profile hσ hσ'
  obtain ⟨r,t,hr₀,ht₀,hτ,_,_,hh⟩ :=
    Causal.contrast_exists q q d s hg ha hc one_ne_zero ht
  obtain ⟨v,hv,hsmall⟩ := mild q d y (epoch s c t) hK
  obtain ⟨l,hpair⟩ := tune_pair (r:=r) (t:=t) hh.inside hh.apart hv
  refine ⟨y,σ,hσ,q,r,t,l,v,hy,hsize,hg,hr₀,ht₀,hτ,fun x hx hx₁ => ?_⟩
  rw [bright_eq,bright_eq]
  constructor
  · exact half (Spectrum.Spectator.kick_unitary ..) (Spectrum.Spectator.kick_unitary ..) hpair hx₁
  have hi : pairKick q d y 0 (epoch s c r) = 1 := by
    simp only [pairKick,neg_zero,Fock.Pulse.localUnitary,Fock.Pulse.U_zero,mul_one]
  unfold marginal law updated act
  rw [hi]
  exact idle (Spectrum.Spectator.kick_unitary ..) hx₁ (hsmall x hx)

theorem Ready.impact (H : Ready R N q d y C K) {r t : Reading a}
    {l v : ℝ} (hl : |l| ≤ C) (hv : |v| ≤ C)
    (hi : ∀ x ∈ K, ‖x‖ = 1 →
        flags q d y s c r t l v x bright = 1/2 ∧
        3/4 < flags q d y s c r t 0 v x bright) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 →
      sample R (N h) q d y h β r t l v x univ bright + 1/8 <
        sample R (N h) q d y h β r t 0 v x univ bright := by
  filter_upwards [H.near,R.loss_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/96))]
    with h hn he β hm x hx hx₁
  have hz : |(0:ℝ)| ≤ C := by rw [abs_zero]; exact (abs_nonneg l).trans hl
  have h₁ := hn.event H.reach hm hx hx₁ r t hl hv univ bright
  have h₀ := hn.event H.reach hm hx hx₁ r t hz hv univ bright
  rw [displays_all,one_mul] at h₁ h₀
  linarith only [he,(hi x hx hx₁).1,(hi x hx hx₁).2,(abs_le.mp h₁).2,(abs_le.mp h₀).1]

#print axioms bright_eq
#print axioms rotor_idle
#print axioms no_first_test
#print axioms intervention
#print axioms Ready.impact

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
