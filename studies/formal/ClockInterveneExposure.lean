import Formal.ClockIntervenePulseLimit
import Formal.ClockInterveneFit

/-! An unobserved system correlated with the controlled side can be charged by its distance from independent preparation. The bound holds for every common effect. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
variable {T Z X Y : Type}

/-- Apply a phase to the controlled part and do nothing to the remainder. -/
def operate (u : T → ℂ) (ρ : Table (T × Z)) :=
  kick (fun i => u i.1) ρ

theorem on_product (u : T → ℂ) (σ : Table T) (τ : Table Z) :
    operate u (tensor σ τ) = tensor (kick u σ) τ := by
  funext i j
  simp only [operate,kick,tensor,withProgram,mul_assoc]

variable [Fintype T] [Fintype Z]
theorem shifted_close {ρ σ : Table (T × Z)} {d : ℝ} (h : Close ρ σ d)
    {u : T → ℂ} (k : ∀ x, u x * conj (u x) = 1) {A : Table (T × Z)} (f : Binary A) :
    |(weight (operate u ρ) A).re - (weight (operate u σ) A).re| ≤ d := by
  have t (r : Table (T × Z)) :
      weight (operate u r) A = weight r (conjugate (fun x => u x.1) A) := by
    unfold weight operate kick conjugate
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [t,t]
  exact h _ (binary_pull _ (fun i => k i.1) f)

/-- The state inside the boundary need only have a stationary marginal.
No energy law for the uncontrolled system is used in this implication. -/
theorem exposure {ρ : Table (T × Z)} {c : ℝ} (k : Close ρ (separate ρ) c)
    {H : T → ℝ} (s : Invariant H (left ρ))
    {A : Table (T × Z)} (f : Binary A) :
    |(weight ρ A).re - (weight (operate (wave ∘ H) ρ) A).re| ≤ 2*c := by
  have b := shifted_close k (u := wave ∘ H) (fun i => wave_unit _) f
  have z : operate (wave ∘ H) (separate ρ) = separate ρ := by
    rw [separate,on_product,fixed_state s]
  rw [z] at b
  have a := abs_le.mp (k _ f)
  have y := abs_le.mp b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [Fintype X] [Fintype Y]

def chance (E : X → ℝ) (G : Y → ℝ)
    (ρ A : Table ((Pair × X × Y) × Z)) (a b : Bool) :=
  (weight (operate (localGate E G a b) ρ) A).re

theorem residual {E : X → ℝ} {G : Y → ℝ}
    {ρ A : Table ((Pair × X × Y) × Z)} {c : ℝ} (k : Close ρ (separate ρ) c)
    (s : Invariant (sumLaw energy (sumLaw E G)) (left ρ)) (f : Binary A) :
    |chance E G ρ A false false - chance E G ρ A true true| ≤ 2*c := by
  have z : operate (localGate E G false false) ρ = ρ := by
    funext i j
    simp [operate,kick,localGate,arm]
  rw [chance,chance,z,together]
  exact exposure k s f

theorem budget {E : X → ℝ} {G : Y → ℝ}
    {ρ A : Table ((Pair × X × Y) × Z)} {c d : ℝ} (k : Close ρ (separate ρ) c)
    (s : Invariant (sumLaw energy (sumLaw E G)) (left ρ)) (f : Binary A)
    (fit : ∀ a b, |rate (set a b target) - chance E G ρ A a b| ≤ d) :
    1/4 ≤ c + d := by
  have p := fit false false
  have q := fit true true
  rw [target_table] at p q
  norm_num at p q
  linarith [(abs_le.mp p).2,(abs_le.mp q).1,(abs_le.mp (residual k s f)).2]
end Pulse

end ClockNetwork.Intervene.Carrier
