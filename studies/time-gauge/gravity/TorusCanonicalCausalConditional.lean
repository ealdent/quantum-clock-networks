import TorusCanonicalCausalJoint

/-! # Conditioning the port on a positive-mass subset of clock records -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Spectrum (ArrayClock Protocol displacement_pos)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {τ : ℝ} {p₀ : Profile τ} {b₀ : Slot}
  {L : ArrayClock p₀ b₀ s c a} {R : Protocol P L K} {N : ℝ → ℕ}

theorem Question.chance_one (Q : Question a) (p : Profile δ) (q : Profile σ)
    (b d : Slot) (s c : ℝ) :
    Q.chance p q b d s c 1 ∈ Icc (0:ℝ) 1 := by
  have hu : ‖Q.predicted p q b d s c‖ = 1 := twist_unit p q b d _ _ _ _ _ _ _ _
  have hh := norm_sub_le (Q.predicted p q b d s c) Q.phase
  rw [Q.unit,hu] at hh
  change ‖Q.predicted p q b d s c - Q.phase‖^2/4 ∈ Icc (0:ℝ) 1
  exact ⟨by positivity,by nlinarith [norm_nonneg (Q.predicted p q b d s c - Q.phase)]⟩

/-- Actual Born denominator with the port forgotten. -/
def mass (R : Protocol P L K) (h : ℝ) (β : ScaleTT.Frame) (u₀ : Reading a)
    (x : Fock.Space) (S : Finset (R.Tape h)) : ℝ :=
  ∑ r ∈ S, ev (R.live h β u₀ x) (Cascade.effect (R.kraus h) r)

/-- The joint experiment always uses the same follow-up question Q here.
The event S can select any subset of tapes, for example a display bin. -/
def conditional (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (h : ℝ) (β : ScaleTT.Frame) (u₀ : Reading a) (Q : Question a)
    (x : Fock.Space) (S : Finset (R.Tape h)) : ℝ :=
  (∑ r ∈ S, ev (R.live h β u₀ x) (joint R n p q b d h β u₀ (fun _ => Q) ⟨r,1⟩)) /
    mass R h β u₀ x S

private theorem conditional_bound {e T p A B m : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (ha : |A - T*p| ≤ e) (hb : |B - T*(1-p)| ≤ e) (hm : m = B+A) (hm' : 0 < m) :
    |A/m - p| ≤ e/m := by
  rw [div_sub' hm'.ne',abs_div,abs_of_pos hm']
  apply div_le_div_of_nonneg_right _ hm'.le
  rw [hm,show A - (B+A)*p = (1-p)*(A-T*p) - p*(B-T*(1-p)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_nonneg hp.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hb hp.1)).trans_eq (by ring)

theorem Faithful.conditioned {n : ℕ} {h : ℝ} (H : Faithful R n p q b d h)
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) {x : Fock.Space} (hx : x ∈ K)
    (hx1 : ‖x‖ = 1) (u₀ : Reading a) (Q : Question a)
    (hf : Q.fits (R.steps h) (_root_.Metric.closedBall 0 (R.steps h:ℝ)))
    (S : Finset (R.Tape h)) (hS : 0 < mass R h β u₀ x S) :
    |conditional R n p q b d h β u₀ Q x S - Q.chance p q b d s c 1| ≤
      R.loss h / mass R h β u₀ x S := by
  let f (i : Fin 2) (r : R.Tape h) :=
    ev (R.live h β u₀ x) (joint R n p q b d h β u₀ (fun _ => Q) ⟨r,i⟩)
  have hh (i : Fin 2) :
      |(∑ r ∈ S, f i r) - (∑ r ∈ S, R.law h u₀ r)*Q.chance p q b d s c i| ≤ R.loss h := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => abs_nonneg _)).trans ?_
    exact H β hm x hx hx1 u₀ (fun _ => Q) (fun _ => hf) i
  refine conditional_bound (Q.chance_one p q b d s c) (hh 1) (hh 0) ?_ hS
  rw [mass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← joint_register R n p q b d h β u₀ (fun _ => Q),Fin.sum_univ_two,map_add]

theorem Together.conditioned (H : Together R N p q b d) {m : ℝ}
    (hmass : 0 < m) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ u₀ : Reading a, ∀ Q : Question a,
      Q.fits (R.steps h) (_root_.Metric.closedBall 0 (R.steps h:ℝ)) →
      ∀ S : Finset (R.Tape h), m ≤ mass R h β u₀ x S →
      |conditional R (N h) p q b d h β u₀ Q x S - Q.chance p q b d s c 1| < ε := by
  filter_upwards [H.adaptive,R.loss_small.eventually (gt_mem_nhds (mul_pos he hmass))]
    with h hh hl β hm x hx hx1 u₀ Q hf S hS
  refine (hh.conditioned hm hx hx1 u₀ Q hf S (hmass.trans_le hS)).trans_lt ?_
  exact (div_lt_iff₀ (hmass.trans_le hS)).mpr
    (lt_of_lt_of_le hl (mul_le_mul_of_nonneg_left hS he.le))

#print axioms Question.chance_one
#print axioms Faithful.conditioned
#print axioms Together.conditioned

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
