import Formal.ClockAbstainCoefficients

/-!
The two conclusive effects and their complement form a
measurement. All three commute with the separate energies
and with the unknown common diagonal phases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

theorem device (h : State ρ) (H F : Z → ℝ) (s : ℝ) : Device (test H F ρ s) := by
  constructor
  · intro f
    apply effect
    refine ⟨permutes h _ _ _,symmetric h _ _ _ _,fun x => (modulus _ _ _ _ _ x).le,fun x => ?_⟩
    rw [modulus]
    have r := range H F ρ s x
    linarith only [r.2,mul_nonneg r.1 (abs_nonneg (wave F s x).re)]
  rw [test,test,sum_paired]
  apply effect
  refine ⟨fun x => by simp only [permutes h],fun x => by rw [map_add,symmetric h,symmetric h],
    fun x => ?_,fun x => ?_⟩
  · rw [together]
    have y : |(wave F s x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (unit F s true x)
    linarith only [mul_le_mul_of_nonneg_left y (range H F ρ s x).1]
  rw [together]
  linarith only [(range H F ρ s x).2]

theorem laws (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (f : Bool) : Legal H (test H F ρ s f) := by
  apply legal
  intro x g
  by_contra b
  apply g
  simp [entry,amount,Enabled,b]

theorem residual [DecidableEq Z] {T U : Operator Z} {A : Mat Z}
    (h : Commute A (LinearMap.toMatrix' T)) (g : Commute A (LinearMap.toMatrix' U)) :
    Commute A (LinearMap.toMatrix' (1 - (T+U))) := by
  rw [map_sub,LinearMap.toMatrix'_one,map_add]
  exact (Commute.one_right A).sub_right (h.add_right g)

theorem all_laws (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (k : Option Bool) :
    Legal H (record (test H F ρ s) k) := by
  cases k with
  | some f => exact laws _ _ _ _ f
  | none =>
    have p := laws H F ρ s true
    have q := laws H F ρ s false
    unfold Legal at *
    simp only [record]
    exact ⟨residual p.1 q.1,residual p.2.1 q.2.1,fun d => residual (p.2.2 d) (q.2.2 d)⟩

end ClockNetwork.Abstain
