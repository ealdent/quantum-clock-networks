import TorusCanonicalCausalPresent
import TorusCanonicalAdaptive

/-! # Joint comparison with a complete clock record on one preparation -/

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

/-- The full record and the final binary output. -/
abbrev Record (R : Protocol P L K) (h : ℝ) := Cascade.Joint (fun _ : R.Tape h => 2)

/-- The first measurement is the actual growing clock instrument. Only its
record, and not its input, is copied. The follow-up question may depend on
that entire record. The slice u₀ on which it is asked is a supplied offset. -/
def joint (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (h : ℝ) (β : ScaleTT.Frame) (u₀ : Reading a) (Q : R.Tape h → Question a) :
    Record R h → End :=
  Cascade.jointEffect (m:=fun _ : R.Tape h => 2) (R.kraus h)
    (fun r => (Q r).present P n p q b d h β u₀)

theorem joint_valid (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (h : ℝ) (β : ScaleTT.Frame) (u₀ : Reading a) (Q : R.Tape h → Question a) :
    IsPOVM (fun k => joint R n p q b d h β u₀ Q ((Fintype.equivFin (Record R h)).symm k)) :=
  Cascade.joint_povm (m:=fun _ : R.Tape h => 2) (R.complete h)
    (fun r => (Q r).present_valid P n p q b d h β u₀)

/-- Retaining the tape and discarding the additional port has exactly the
original clock statistics, even for record-dependent questions. -/
theorem joint_register (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ)
    (b d : Slot) (h : ℝ) (β : ScaleTT.Frame) (u₀ : Reading a) (Q : R.Tape h → Question a)
    (r : R.Tape h) :
    ∑ i, joint R n p q b d h β u₀ Q ⟨r,i⟩ = Cascade.effect (R.kraus h) r :=
  Cascade.joint_marginal (m:=fun _ : R.Tape h => 2) (R.kraus h)
    (fun r => (Q r).present_valid P n p q b d h β u₀) r

private theorem norm_bit {F : Fin 2 → End} (hf : IsPOVM F) (i : Fin 2) : ‖F i‖ ≤ 1 := by
  have h := Cascade.povm_combination hf (fun j => if j = i then 1 else 0)
    (by intro j; by_cases h : j = i <;> simp [h])
  have hz (T : End) : (0:ℂ) • T = 0 := zero_smul ℂ T
  fin_cases i <;> simpa [hz] using h

/-- A single uniform row estimate, even for tape-adaptive questions. -/
def Faithful (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ)
    (b d : Slot) (h : ℝ) : Prop :=
  ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ‖x‖ = 1 → ∀ u₀ : Reading a,
    ∀ Q : R.Tape h → Question a,
    (∀ r, (Q r).fits (R.steps h) (_root_.Metric.closedBall 0 (R.steps h:ℝ))) →
    ∀ i : Fin 2,
      ∑ r : R.Tape h, |ev (R.live h β u₀ x) (joint R n p q b d h β u₀ Q ⟨r,i⟩) -
        R.law h u₀ r * (Q r).chance p q b d s c i| ≤ R.loss h

theorem Together.adaptive (H : Together R N p q b d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Faithful R (N h) p q b d h := by
  filter_upwards [H.report,R.steady] with h hh hs β hm x hx hx1 u₀ Q hf i
  simp only [joint,Cascade.joint_born]
  refine R.adaptive_bound hs hm hx hx1 u₀
    (fun r => (Q r).present P (N h) p q b d h β u₀ i)
    (fun r => (Q r).chance p q b d s c i)
    (fun r => norm_bit ((Q r).present_valid P _ _ _ _ _ _ _ _) i) ?_
  intro r
  have hR := hh β hm x hx (Q r) (hf r)
  have hv := (Q r).probability ((R.input_norm h x).trans hx1) hR i
  have he : R.live h β u₀ x = clockU (atPlanck β h) ρ w u₀.val (R.input h x) := rfl
  rw [he,Question.present_born]
  exact hv.le

/-- Full L¹ error, counting both ports and the complete clock record. -/
theorem Faithful.variation {n : ℕ} {h : ℝ} (H : Faithful R n p q b d h)
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) {x : Fock.Space} (hx : x ∈ K)
    (hx1 : ‖x‖ = 1) (u₀ : Reading a) (Q : R.Tape h → Question a)
    (hf : ∀ r, (Q r).fits (R.steps h) (_root_.Metric.closedBall 0 (R.steps h:ℝ))) :
    ∑ r : Record R h, |ev (R.live h β u₀ x) (joint R n p q b d h β u₀ Q r) -
      R.law h u₀ r.1 * (Q r.1).chance p q b d s c r.2| ≤ 2 * R.loss h := by
  rw [Fintype.sum_sigma]
  simp_rw [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (H β hm x hx hx1 u₀ Q hf 0) (H β hm x hx hx1 u₀ Q hf 1)

#print axioms joint_valid
#print axioms joint_register
#print axioms Together.adaptive
#print axioms Faithful.variation

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
