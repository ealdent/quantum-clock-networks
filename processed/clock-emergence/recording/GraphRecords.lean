import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A graph without an ordering of vertices. Variables are the amplitudes in a
common frame, indexed by vertex and memory outcome. Components not read by
the observer are absorbed into one arbitrary inner product space. The
Born-rule and purification reduction from operators is in README.md.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace GraphRecords

variable {V M E K : Type} [Fintype M] [Fintype E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Network (V E : Type) where
  a : E → V
  b : E → V
  w : E → ℝ
  pos : ∀ e, 0 < w e

def Network.Linked (g : Network V E) (x y : V) : Prop :=
  ∃ e, (g.a e = x ∧ g.b e = y) ∨ (g.b e = x ∧ g.a e = y)

def Network.Connected (g : Network V E) : Prop :=
  ∀ x y, Relation.ReflTransGen g.Linked x y

def prob (v : V → M → K) (x : V) (m : M) : ℝ := ‖v x m‖ ^ 2

def step (v : V → M → K) (x y : V) : ℝ :=
  ∑ m, ‖v x m - v y m‖ ^ 2

def energy (g : Network V E) (v : V → M → K) : ℝ :=
  ∑ e, g.w e * step v (g.a e) (g.b e)

def cost (g : Network V E) (p : V → M → ℝ) : ℝ :=
  ∑ e, g.w e * ∑ m, (Real.sqrt (p (g.a e) m) - Real.sqrt (p (g.b e) m)) ^ 2

def signal (v : V → M → K) (x y : V) : ℂ :=
  ∑ m, ⟪v x m, v y m⟫_ℂ

def overlap (p : V → M → ℝ) (x y : V) : ℝ :=
  ∑ m, Real.sqrt (p x m) * Real.sqrt (p y m)

omit [Fintype M] [InnerProductSpace ℂ K] in
theorem root_prob (v : V → M → K) (x : V) (m : M) :
    Real.sqrt (prob v x m) = ‖v x m‖ := Real.sqrt_sq (norm_nonneg _)

omit [InnerProductSpace ℂ K] in
theorem lower (g : Network V E) (v : V → M → K) :
    cost g (prob v) ≤ energy g v := by
  apply sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (g.pos e).le
  apply sum_le_sum
  intro m _
  rw [root_prob, root_prob, sq_le_sq, abs_of_nonneg (norm_nonneg _)]
  exact abs_norm_sub_norm_le _ _

theorem upper (v : V → M → K) (x y : V) :
    ‖signal v x y‖ ≤ overlap (prob v) x y := by
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro m _
  rw [root_prob, root_prob]
  exact norm_inner_le_norm _ _

def roots (p : V → M → ℝ) (x : V) (m : M) : ℂ := Real.sqrt (p x m)

omit [Fintype M] in
theorem realizes (p : V → M → ℝ) (h : ∀ x m, 0 ≤ p x m) :
    prob (roots p) = p := by
  funext x m
  rw [prob, roots, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (h x m)]

theorem tightEnergy (g : Network V E) (p : V → M → ℝ) :
    energy g (roots p) = cost g p := by
  simp only [energy, step, roots, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, cost]

theorem tightSignal (p : V → M → ℝ) (x y : V) :
    signal (roots p) x y = (overlap p x y : ℂ) := by
  rw [signal, overlap, Complex.ofReal_sum]
  apply sum_congr rfl
  intro m _
  change (↑(Real.sqrt (p y m)) : ℂ) * star (↑(Real.sqrt (p x m)) : ℂ) = _
  simp [mul_comm]

theorem optimum (g : Network V E) (v : V → M → K) :
    ∃ u : V → M → ℂ, prob u = prob v ∧ energy g u = cost g (prob v) ∧
      energy g u ≤ energy g v ∧
      ∀ x y, signal u x y = (overlap (prob v) x y : ℂ) ∧
        ‖signal v x y‖ ≤ ‖signal u x y‖ := by
  refine ⟨roots (prob v), realizes _ (fun _ _ => sq_nonneg _), tightEnergy _ _,
    (tightEnergy _ _).trans_le (lower g v), fun x y => ⟨tightSignal _ _ _, ?_⟩⟩
  rw [tightSignal, Complex.norm_real, Real.norm_eq_abs]
  exact (upper v x y).trans (le_abs_self _)

omit [InnerProductSpace ℂ K] in
theorem zeroConstant (g : Network V E) (c : g.Connected) (v : V → M → K)
    (h : energy g v = 0) (x y : V) : v x = v y := by
  have stepNN (e : E) : 0 ≤ step v (g.a e) (g.b e) :=
    sum_nonneg (fun i _ => sq_nonneg _)
  have z (e : E) : v (g.a e) = v (g.b e) := by
    have k := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (g.pos i).le (stepNN i))).mp h e (mem_univ e)
    have t := (mul_eq_zero.mp k).resolve_left (g.pos e).ne'
    funext m
    have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp t m (mem_univ m)
    simpa [sub_eq_zero] using a
  induction c x y with
  | refl => rfl
  | tail _ l ih =>
    apply ih.trans
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := l
    · exact z e
    · exact (z e).symm

variable [Fintype V]

omit [InnerProductSpace ℂ K] in
theorem noRecord (g : Network V E) (c : g.Connected) (v : V → M → K)
    (h : energy g v = 0) (x : V) (m : M) :
    (Fintype.card V : ℝ) * prob v x m = ∑ y, prob v y m := by
  symm
  calc
    _ = ∑ _y : V, prob v x m := sum_congr rfl fun y _ => by
      rw [prob, prob, zeroConstant g c v h y x]
    _ = _ := by simp

omit [InnerProductSpace ℂ K] in
theorem chance (g : Network V E) (c : g.Connected) (v : V → V → K)
    (h : energy g v = 0) (n : ∑ x, ∑ m, prob v x m = 1) :
    (Fintype.card V : ℝ) * (∑ x, prob v x x) = 1 := by
  rw [mul_sum]
  simp_rw [noRecord g c v h]
  rw [sum_comm, n]

end GraphRecords

#print axioms GraphRecords.optimum
#print axioms GraphRecords.noRecord
#print axioms GraphRecords.chance
