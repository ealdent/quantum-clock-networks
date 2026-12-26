import Formal.ClockInterveneBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Purified amplitudes. The Boolean index is the physical occupation at Bob.
The other index can include the rest of the experiment, a purification and
any private environment. The same map is used for every pair of commands.
No assumption on its spectrum, locality or action outside the tested subspace.
-/
noncomputable section
namespace ClockNetwork.Intervene
open scoped ComplexConjugate
open Complex Finset

abbrev Ket (D : Type*) := Bool → D → ℂ

variable {D E : Type*} [Fintype D] [Fintype E]

def mass (a : D → ℂ) := ∑ k, normSq (a k)
def innerPart (a b : D → ℂ) := ∑ k, conj (a k) * b k
def ip (x y : Ket D) := innerPart (x true) (y true) + innerPart (x false) (y false)
def prob (x : Ket D) := mass (x true)
def Normal (x : Ket D) := prob x + mass (x false) = 1

theorem self_part (v : D → ℂ) : innerPart v v = (mass v : ℂ) := by
  unfold innerPart mass
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_comm, Complex.mul_conj]

theorem mass_pos (v : D → ℂ) : 0 ≤ mass v := sum_nonneg fun _ _ => normSq_nonneg _

theorem normal_iff (x : Ket D) : Normal x ↔ ip x x = 1 := by
  rw [ip, self_part, self_part, ← Complex.ofReal_add, Complex.ofReal_eq_one]
  rfl

theorem prob_range {x : Ket D} (h : Normal x) : 0 ≤ prob x ∧ prob x ≤ 1 :=
  ⟨mass_pos _, by unfold Normal at h; linarith [mass_pos (x false)]⟩

theorem cs_part (x y : D → ℂ) :
    ‖innerPart x y‖ ≤ Real.sqrt (mass x) * Real.sqrt (mass y) := by
  rw [← Real.sqrt_mul (mass_pos _)]
  apply Real.le_sqrt_of_sq_le
  simp only [innerPart, mass, Complex.normSq_eq_norm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun k => conj (x k) * y k)) 2) ?_
  simp_rw [norm_mul, Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

theorem binary {x y : Ket D} (hx : Normal x) (hy : Normal y) :
    ‖ip x y‖ ≤ affinity (prob x) (prob y) := by
  have xx : mass (x false) = 1-prob x := by unfold Normal at hx; linarith
  have yy : mass (y false) = 1-prob y := by unfold Normal at hy; linarith
  rw [affinity, ← xx, ← yy]
  exact le_trans (norm_add_le _ _) (add_le_add (cs_part _ _) (cs_part _ _))

/-- There is exactly one token before the contact. The phase on the
occupied rail is chosen locally and independently at each end. -/
def commands (a b : Bool) (x : Ket D) : Ket D :=
  fun occupied => if (if occupied then b else a) then -x occupied else x occupied

def mark (x : Ket D) := commands false true x

theorem mass_neg (v : D → ℂ) : mass (-v) = mass v := by
  simp [mass]

theorem unchanged (x : Ket D) (a b : Bool) : prob (commands a b x) = prob x := by
  cases b <;> simp [commands, prob, mass_neg]

theorem marked {x : Ket D} (hx : Normal x) : Normal (mark x) := by
  simpa [Normal, mark, commands, prob, mass_neg] using hx

theorem overlap {x : Ket D} (hx : Normal x) :
    ip x (mark x) = ((1-2*prob x : ℝ) : ℂ) := by
  have f : innerPart (x true) (-(x true)) = -innerPart (x true) (x true) := by
    simp [innerPart, sum_neg_distrib]
  have g : mass (x false) = 1-prob x := by unfold Normal at hx; linarith
  change innerPart (x true) (-(x true)) + innerPart (x false) (x false) = _
  rw [f, self_part, self_part, g]
  unfold prob
  push_cast
  ring

/-- The purifying map of any fixed channel with all outcomes retained.
Oddness is explicit for passing from one marked rail to the other. -/
structure Contact (D E : Type*) [Fintype D] [Fintype E] where
  run : Ket D → Ket E
  iso : ∀ x y, ip (run x) (run y) = ip x y
  neg : ∀ x, run (-x) = -run x

variable (T : Contact D E) (x : Ket D)

theorem output_normal (hx : Normal x) : Normal (T.run x) :=
  (normal_iff _).mpr (by rw [T.iso]; exact (normal_iff _).mp hx)

theorem response (a b : Bool) :
    prob (T.run (commands a b x)) =
      if a ^^ b then prob (T.run (mark x)) else prob (T.run x) := by
  have a₀ : commands false false x = x := by funext z; cases z <;> rfl
  have a₁ : commands true false x = -mark x := by
    funext z; cases z <;> simp [mark, commands]
  have a₂ : commands true true x = -x := by funext z; cases z <;> rfl
  cases a <;> cases b <;> simp [a₀, a₁, a₂, T.neg, prob, mass_neg]
  rfl

theorem born (hx : Normal x) :
    Compatible (prob x) (prob (T.run x)) (prob (T.run (mark x))) := by
  have hp := output_normal T x hx
  have hq := output_normal T _ (marked hx)
  refine ⟨(prob_range hx).1,(prob_range hx).2,(prob_range hp).1,(prob_range hp).2,
    (prob_range hq).1,(prob_range hq).2, ?_⟩
  have h := binary hp hq
  rwa [T.iso, overlap hx, Complex.norm_real, Real.norm_eq_abs] at h

def hit (a b : Bool) :=
  if a ^^ b then prob (T.run (commands a b x)) else 1 - prob (T.run (commands a b x))

def win := (hit T x false false + hit T x false true +
  hit T x true false + hit T x true true)/4

theorem fair_coins : win T x = score (prob (T.run x)) (prob (T.run (mark x))) := by
  simp [win, hit, response, score]
  ring

/-- Even matching one marginal before and after the unmarked contact is
enough. Full stationarity of any larger closed state implies this premise
when both readings test the same occupation. -/
theorem occupation_bound (hx : Normal x) (fixed : prob x = prob (T.run x)) :
    win T x ≤ ceiling := by
  have b := born T x hx
  rw [fixed] at b
  rw [fair_coins]
  exact stationary_score b

end ClockNetwork.Intervene
