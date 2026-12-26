import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort

/-!
A grounded stationary constraint. The reference coordinate is separate to avoid
giving the other sites a numbering. A acts on differences from the reference.
The payload can be any complex vector space, including a reference system.
-/
noncomputable section
open Finset
namespace ClockFlow

variable {P E : Type*} [Fintype P] [AddCommGroup E] [Module ℂ E]

def act (A : Matrix P P ℂ) (x : P → E) : P → E :=
  fun i => ∑ j, A i j • x j

theorem act_mul (A B : Matrix P P ℂ) (x : P → E) :
    act (A * B) x = act A (act B x) := by
  funext i
  simp only [act, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]

theorem act_id [DecidableEq P] (x : P → E) : act (1 : Matrix P P ℂ) x = x := by
  funext i
  simp [act, Matrix.one_apply, ite_smul]

theorem act_neg (A : Matrix P P ℂ) (x : P → E) :
    act A (-x) = -act A x := by
  funext i
  simp [act]

/-- Bare off-reference block of H applied to the amplitudes X. -/
def current (A : Matrix P P ℂ) (o : E) (X : P → E) :=
  act A (fun i => X i - o)

/-- The full equation (H + detunings) X = 0. The w's denote the local
detunings applied to the amplitudes. There is no transfer direction here. -/
def Closed (A : Matrix P P ℂ) (o : E) (X : P → E) (wo : E) (w : P → E) : Prop :=
  -(∑ i, current A o X i) + wo = 0 ∧ current A o X + w = 0

/-- K is the grounded Green matrix, possibly after local calibration. -/
def Balanced (K : Matrix P P ℂ) (o : E) (x : P → E) (wo : E) (w : P → E) : Prop :=
  wo + ∑ i, w i = 0 ∧ ∀ i, x i = o - act K w i

theorem closed_iff [DecidableEq P] {A L : Matrix P P ℂ}
    (ha : A * L = 1) (hl : L * A = 1)
    (o : E) (X : P → E) (wo : E) (w : P → E) :
    Closed A o X wo w ↔ Balanced L o X wo w := by
  have solve : current A o X + w = 0 ↔ ∀ i, X i = o - act L w i := by
    rw [add_eq_zero_iff_eq_neg]
    constructor
    · intro h i
      have e := congrArg (act L) h
      rw [current, ← act_mul, hl, act_id, act_neg] at e
      have ei : X i - o = -act L w i := congrFun e i
      exact sub_eq_iff_eq_add.mp ei |>.trans (by abel)
    · intro h
      have e : (fun i => X i - o) = -act L w := by
        funext i
        rw [h i, Pi.neg_apply]
        abel
      rw [current, e, act_neg, ← act_mul, ha, act_id]
  unfold Closed Balanced
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨?_, solve.mp h'⟩
    rw [add_eq_zero_iff_eq_neg.mp h'] at h
    simpa [add_comm] using h
  · rintro ⟨h,h'⟩
    have hh := solve.mpr h'
    refine ⟨?_, hh⟩
    rw [add_eq_zero_iff_eq_neg.mp hh]
    simpa [add_comm] using h

/-- Local shifts of origin, including at the reference. -/
def recenter [DecidableEq P] (L : Matrix P P ℂ) (d : P → ℂ) (h : ℂ) :
    Matrix P P ℂ := Matrix.of fun i j => L i j - h - if i = j then d i else 0

theorem recenter_act [DecidableEq P] (L : Matrix P P ℂ) (d : P → ℂ) (h : ℂ)
    (w : P → E) (i : P) :
    act (recenter L d h) w i = act L w i - h • (∑ j, w j) - d i • w i := by
  simp [act, recenter, sub_smul, ite_smul, sum_sub_distrib, smul_sum]

theorem recenter_iff [DecidableEq P] (L : Matrix P P ℂ) (d : P → ℂ) (h : ℂ)
    (o : E) (X : P → E) (wo : E) (w : P → E) :
    Balanced L o X wo w ↔
      Balanced (recenter L d h) (o + h • wo) (fun i => X i + d i • w i) wo w := by
  unfold Balanced
  refine and_congr_right fun e => ?_
  rw [add_eq_zero_iff_eq_neg] at e
  apply forall_congr'
  intro i
  dsimp only
  rw [recenter_act, e, smul_neg]
  constructor
  · intro hx
    rw [hx]
    abel
  · intro hx
    calc
      X i = (X i + d i • w i) - d i • w i := by abel
      _ = _ := by rw [hx]; abel

/-- In the zero block, operator-valued insertions contribute only an unordered
sum. No commutativity of the local operators is used. -/
theorem zero_iff (o : E) (X : P → E) (wo : E) (w : P → E) :
    Balanced 0 o X wo w ↔ wo + ∑ i, w i = 0 ∧ ∀ i, X i = o := by
  simp [Balanced, act]

/-- A single coordinate determines a bare solution, also for vector amplitudes. -/
theorem bare [DecidableEq P] {A L : Matrix P P ℂ}
    (ha : A * L = 1) (hl : L * A = 1) (o : E) (X : P → E) :
    Closed A o X 0 0 ↔ ∀ i, X i = o := by
  rw [closed_iff ha hl]
  simp [Balanced, act]

end ClockFlow
