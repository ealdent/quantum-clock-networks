import Formal.ClockAbstainBlock

/-!
An unambiguous measurement never fires on the wrong
input. Every averaged block has a nonnegative contribution,
so each wrong term must vanish separately. The remaining
two conclusive terms obey the scalar limit.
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

def reward (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (x : Z × Z) :=
  cap (population ρ x) (strength ρ x) (wave F s x)

def rate (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := ∑ x, reward F ρ s x

theorem sum_rule (V : Bool → Operator (Z × Z)) (h : State ρ)
    (F : Z → ℝ) (t s : ℝ) (label input : Bool) :
    ∑ k : Key Z, answer V F (rotate (code k) ρ) t s label input =
      (Fintype.card (Key Z):ℝ) * ∑ x, term (V label) F ρ s input x := by
  simp only [answer,twin_rotate,average,regroup _ h]

theorem excludes (h : State ρ) (g : Device V) (a : Certain V F ρ t s) (f : Bool)
    (x : Z × Z) : term (V f) F ρ s (!f) x = 0 := by
  have r := sum_rule V h F t s f (!f)
  simp only [fun k => a (code k) (unit_code k) f,sum_const_zero] at r
  have p := (mul_eq_zero.mp r.symm).resolve_left (by positivity)
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => term_nn h (g.1 f) F s (!f) i)).mp p x (mem_univ _)

theorem two (g : Device U) (i j : Z) :
    ‖edge (U true) i j + edge (U false) i j‖ ≤
      1-(centre (U true) i j + centre (U false) i j) := by
  have b := bound (complement g.2) i j
  rwa [(other _ _ _).1,(other _ _ _).2,norm_neg,(sum_entries _ _ _ _).1,
    (sum_entries _ _ _ _).2] at b

theorem block_limit (h : State ρ) (g : Device V) (a : Certain V F ρ t s) (x : Z × Z) :
    (term (V true) F ρ s true x + term (V false) F ρ s false x)/2 ≤ reward F ρ s x :=
  limit (data h x).1 (data h x).2 (bound (g.1 true) x x.swap)
    (bound (g.1 false) _ _) (two g _ _) (unit F s true x)
    (excludes h g a true x) (excludes h g a false x)

def fair (V : Bool → Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) :=
  (answer V F ρ t s true true + answer V F ρ t s false false)/2

theorem upper (h : State ρ) (g : Device V) (a : Certain V F ρ t s) :
    ∃ d, UnitPhases d ∧ fair V F (rotate d ρ) t s ≤ rate F ρ s ∧
      ∃ f, answer V F (rotate d ρ) t s f f ≤ rate F ρ s := by
  have e : ∑ k : Key Z, fair V F (rotate (code k) ρ) t s ≤
      (Fintype.card (Key Z):ℝ) * rate F ρ s := by
    simp only [fair,← sum_div,sum_add_distrib,sum_rule _ h,← mul_add,mul_div_assoc,rate]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sum_add_distrib,Finset.sum_div]
    exact sum_le_sum fun _ _ => block_limit h g a _
  obtain ⟨k,r⟩ := some_le (g:=fun k => fair V F (rotate (code k) ρ) t s) e
  refine ⟨code k,unit_code k,r,?_⟩
  by_contra! m
  unfold fair at r
  linarith only [r,m true,m false]

end ClockNetwork.Abstain
