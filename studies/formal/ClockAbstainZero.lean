import Formal.ClockAbstainCriterion

/-!
If the optimal rate vanishes, no exact detector can
occasionally succeed on a lucky phase. Translating the
finite phase average makes any designated phase one of
the tickets. Every term is nonnegative.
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

theorem any_key (h : State ρ) (g : Device V) (c : Certain V F ρ t s)
    (b : rate F ρ s ≤ 0) (k : Key Z) (f : Bool) :
    answer V F (rotate (code k) ρ) t s f f = 0 := by
  have e (x : Z × Z) : term (V f) F ρ s f x ≤ 2*reward F ρ s x := by
    have a := block_limit h g c x
    have u := term_nn h (g.1 true) F s true x
    have v := term_nn h (g.1 false) F s false x
    cases f <;> linarith
  have p : ∑ x, term (V f) F ρ s f x ≤ 0 :=
    (sum_le_sum fun x _ => e x).trans (by
      rw [← mul_sum]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) b)
  have r := sum_rule V h F t s f f
  have n (u : Key Z) : 0 ≤ answer V F (rotate (code u) ρ) t s f f :=
    (Frozen.interval (prepared (rotate_state h (unit_code u)) F t s f).positive (g.1 f)).1
  apply le_antisymm _ (n k)
  apply (single_le_sum (f := fun u : Key Z => answer V F (rotate (code u) ρ) t s f f)
    (fun u _ => n u) (mem_univ k)).trans
  rw [r]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) p

omit [Fintype Z] in
theorem product (d e : Z → ℂ) (ρ : Mat Z) : rotate e (rotate d ρ) = rotate (e*d) ρ := by
  ext i j
  simp only [rotate,Pi.mul_apply,map_mul]
  ring

theorem impossible (h : State ρ) (g : Device V) (c : Certain V F ρ t s)
    (b : rate F ρ s ≤ 0) {d : Z → ℂ} (p : UnitPhases d) (f : Bool) :
    answer V F (rotate d ρ) t s f f = 0 := by
  have v : rate F (rotate d ρ) s ≤ 0 := by
    simpa only [rate,reward,fun i => (fixed p ρ i).1,fun i => (fixed p ρ i).2] using b
  have u : Certain V F (rotate d ρ) t s := by
    intro e q y
    rw [product]
    exact c _ (fun i => by rw [Pi.mul_apply,norm_mul,p,q,one_mul]) y
  have k := any_key (rotate_state h p) g u v 0 f
  have a : code (0:Key Z) = 1 := by
    funext i;simp [code,SeparableClock.root]
  rwa [product,a,one_mul] at k

theorem possible (h : State ρ) (a : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (t s : ℝ) :
    (∃ V, Device V ∧ Certain V F ρ t s ∧ ∃ d, UnitPhases d ∧
      ∃ f, 0 < answer V F (rotate d ρ) t s f f) ↔ 0 < rate F ρ s := by
  constructor
  · rintro ⟨V,g,c,d,p,f,v⟩
    by_contra! b
    exact v.ne' (impossible h g c b p f)
  intro v
  have p : UnitPhases (1 : Z → ℂ) := fun i => by simp
  exact ⟨test H F ρ s,device h H F s,(minimax h a F t s).1.2.2.1,
    1,p,true,(outcomes h a p F t s true).1.symm ▸ v⟩

end ClockNetwork.Abstain
