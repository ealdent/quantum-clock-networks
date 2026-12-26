import Formal.ClockInterveneBypass

/-! A private switch at each site. Allow any joint fixed two-sign
measurement on all three groups after the switches. The upper bound
uses the specified local comparisons alone. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
variable {T X Y Z : Type}
abbrev Report (T : Type) := Bool → Bool → Table T

def aligned (D : Report T) := D false false + D true true

structure Complete (D : Report T) : Prop where
  pos : ∀ r s, Positive (D r s)
  full : aligned D + (D false true + D true false) = diagOne

theorem binary_event {D : Report T} (f : Complete D) : Binary (aligned D) := by
  refine ⟨plus_pos (f.pos _ _) (f.pos _ _),?_⟩
  rw [← f.full,add_sub_cancel_left]
  exact plus_pos (f.pos _ _) (f.pos _ _)

theorem split_weight [Fintype T] (ρ A B : Table T) :
    weight ρ (A+B) = weight ρ A + weight ρ B := by
  simp only [weight,Pi.add_apply,mul_add,sum_add_distrib]

theorem normalization [Fintype T] {ρ : Table T} (s : State ρ) {D : Report T}
    (f : Complete D) :
    (weight ρ (D false false)).re + (weight ρ (D true true)).re +
    ((weight ρ (D false true)).re + (weight ρ (D true false)).re) = 1 := by
  classical
  have g := congrArg (weight ρ) f.full
  have one : weight ρ diagOne = 1 := by simpa [weight,total,diagOne] using s.one
  rw [aligned,split_weight,split_weight,split_weight,one] at g
  simpa only [add_re,one_re] using congrArg Complex.re g

/-- The lower bound allows every fixed joint detector. -/
def obsError [Fintype T] (ρ : Table T) (D : Report T) (a b : Bool) :=
  (∑ r, ∑ s, |(count target a b r s).re - (weight ρ (D r s)).re|)/2

theorem obs_bound [Fintype T] {ρ : Table T} (h : State ρ) {D : Report T}
    (f : Complete D) (a b : Bool) :
    |rate (set a b target) - (weight ρ (aligned D)).re| ≤ obsError ρ D a b := by
  have c : Complete detector := ⟨detector_pos,complete_detector⟩
  have l := normalization (set_state target_optimal.1 a b) c
  have v := normalization h f
  change (count target a b false false).re + (count target a b true true).re +
    ((count target a b false true).re + (count target a b true false).re) = 1 at l
  rw [rate_counts,aligned,split_weight,add_re]
  simp only [obsError,Fintype.sum_bool]
  have k (r s : Bool) := le_abs_self ((count target a b r s).re - (weight ρ (D r s)).re)
  have j (r s : Bool) := neg_le_abs ((count target a b r s).re - (weight ρ (D r s)).re)
  rw [abs_le]
  constructor <;> linarith [k true false,k true true,k false true,
    k false false,j true false,j true true,j false true,j false false]

variable [Fintype X] [Fintype Y] [Fintype Z]

def errors (E : X → ℝ) (G : Y → ℝ) (ρ : Table ((Pair × X × Y) × Z))
    (D : Report ((Pair × X × Y) × Z)) (a b : Bool) :=
  obsError (operate (localGate E G a b) ρ) D a b

def mean (u : Bool → Bool → ℝ) := (∑ a, ∑ b, u a b)/4

theorem necessary {E : X → ℝ} {G : Y → ℝ} {c : ℝ}
    {ρ : Table ((Pair × X × Y) × Z)} (s : State ρ)
    (p : Invariant (sumLaw energy (sumLaw E G)) (left ρ))
    (k : Close ρ (separate ρ) c) {D : Report ((Pair × X × Y) × Z)} (v : Complete D) :
    let err := errors E G ρ D
    (∀ d, (∀ a b, err a b ≤ d) → 1/4 ≤ c + d) ∧ 1/4 ≤ c + 2*mean err := by
  intro err
  have t (a b : Bool) :
      |rate (set a b target) - chance E G ρ (aligned D) a b| ≤ err a b :=
    obs_bound (ρ := operate (localGate E G a b) ρ)
      (valid (u := fun i : (Pair × X × Y) × Z => localGate E G a b i.1)
        (fun i => unitary E G a b i.1) s) v a b
  constructor
  · exact fun _ f => budget k p (binary_event v) fun a b => (t a b).trans (f _ _)
  have l := t false false
  have r := t true true
  rw [target_table] at l r
  norm_num at l r
  simp only [mean,Fintype.sum_bool]
  linarith [(abs_le.mp l).2,(abs_le.mp r).1,(abs_le.mp (residual k p (binary_event v))).2,
    (abs_nonneg _).trans (t false true),(abs_nonneg _).trans (t true false)]
end Pulse

end ClockNetwork.Intervene.Carrier
