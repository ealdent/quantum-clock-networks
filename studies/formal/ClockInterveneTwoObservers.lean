import Formal.ClockInterveneTwin

/-! No separate test of a row or column suffices. Jointly the rates
force a sharp minimum error, including for an arbitrary fixed reader. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

theorem either_observer (fixed : Bool) :
    State (rival fixed) ∧ Independent (rival fixed) ∧ Invariant whole (rival fixed) ∧
    ∀ b r s, count (rival fixed) fixed b r s = count target fixed b r s ∧
      count (rival fixed) b fixed r s = count target b fixed r s := by
  refine ⟨twin_state _ _,twin_product _ _,rival_stationary _,?_⟩
  intro b r s
  unfold target rival
  simp only [twin_count]
  cases fixed <;> cases b <;> simp [wave]

theorem fair_each (d k a b x : Bool) :
    (∑ y, count (twins d k) a b x y) = 1/2 ∧
    (∑ y, count (twins d k) a b y x) = 1/2 := by
  simp only [Fintype.sum_bool,twin_count,show sgn true = -1 from rfl,
    show sgn false = 1 from rfl]
  constructor <;> ring

theorem target_table (a b : Bool) :
    rate (set a b target) = if a = b then (if a then 1/4 else 3/4) else 1/2 := by
  rw [target,twin_rate]
  cases a <;> cases b <;> norm_num [wave,sgn,div_ofNat_re]

theorem target_optimal :
    State target ∧ Independent target ∧ gap target rate = 1/2 ∧ gain target = 5/8 := by
  refine ⟨twin_state _ _,twin_product _ _,?_⟩
  rw [gain_eq,gap,target_table,target_table]
  norm_num

theorem target_moves : ¬Invariant whole target := by
  intro h
  have y := stationary_gain h target_optimal.2.1
  rw [target_optimal.2.2.2] at y
  norm_num at y

theorem diagonal_floor {u v ε : ℝ} (eq : u = v)
    (a : |3/4-u| ≤ ε) (b : |1/4-v| ≤ ε) : 1/4 ≤ ε := by
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

theorem exclusion {Y : Type} [Fintype Y] {E : Y → ℝ} {ρ : Table (Pair × Y)}
    (h : Invariant (sumLaw energy E) ρ) (sep : Independent ρ)
    (p : Table (Pair × Y) → ℝ) {ε : ℝ}
    (fit : ∀ a b, |rate (set a b target) - p (set a b ρ)| ≤ ε) : 1/4 ≤ ε := by
  have x := fit false false
  have y := fit true true
  rw [target_table] at x y
  exact diagonal_floor (common_reader h sep p).symm x y

theorem crossed_floor {Y : Type} [Fintype Y] {E : Y → ℝ} {ρ σ : Table (Pair × Y)}
    (h : Invariant (sumLaw energy E) ρ) (p : Table (Pair × Y) → ℝ) {ε : ℝ}
    (fit : ∀ a b, |rate (set a b (cross (tensor target target))) -
        p (set a b (cross (tensor ρ σ)))| ≤ ε) : 1/4 ≤ ε := by
  have x := fit false false
  have y := fit true true
  rw [cross_same,show separate target = target from target_optimal.2.1,target_table] at x y
  exact diagonal_floor (crossed_reader h p).symm x y

def radius (ρ σ : Table Box) (a b : Bool) :=
  (∑ r, ∑ s, |(count ρ a b r s).re - (count σ a b r s).re|) / 2

theorem event_to_table (ρ σ : Table Box) (h : State ρ) (k : State σ) (a b : Bool) :
    |rate (set a b ρ) - rate (set a b σ)| ≤ radius ρ σ a b := by
  have plus (f : Table Box) (M N : Table Box) :
      weight f (M+N) = weight f M + weight f N := by
    simp only [weight,Pi.add_apply,mul_add,sum_add_distrib]
  have t (u : Table Box) (n : State u) :
      (count u a b false false).re + (count u a b true true).re +
      ((count u a b false true).re + (count u a b true false).re) = 1 := by
    have q := congrArg (weight (set a b u)) complete_detector
    rw [plus,agreement,plus,plus] at q
    have one : weight (set a b u) diagOne = 1 :=
      (diag_sum _).trans (set_state n _ _).one
    rw [one] at q
    simpa only [count,add_re,one_re] using congrArg Complex.re q
  have g (u : Table Box) : rate (set a b u) =
      (count u a b false false).re + (count u a b true true).re := by
    rw [rate,agreement,plus,add_re]; rfl
  rw [g,g]
  simp only [radius,Fintype.sum_bool]
  have q (r s : Bool) := le_abs_self ((count ρ a b r s).re - (count σ a b r s).re)
  have m (r s : Bool) := neg_le_abs ((count ρ a b r s).re - (count σ a b r s).re)
  rw [abs_le]
  constructor <;> linarith [t ρ h,t σ k,q true false,q true true,q false true,
    q false false,m true false,m true true,m false true,m false false]

end ClockNetwork.Intervene.PairTest
