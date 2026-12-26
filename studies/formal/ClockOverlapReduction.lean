import Formal.ClockOverlapOperator

/-! Evaluate every term on a zero-penalty word. No assumption on
the values of the wave off those words enters the computation. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident
open Resident.Ring (Mask back sep)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n]

def restrict (f : State n) : Wave (Resident.Ring.Legal n) := f ∘ embed

theorem embed_zero (z : Position n) : penalty (embed z) = 0 :=
  (clean _).mpr ⟨z,rfl⟩

theorem at_spin (f : State n) (z : Position n) (i : Fin n) :
    sense i f (embed z) = if i = site z.1 then plus (restrict f) z else 0 := by
  simp only [sense,show (embed z).1 = z.1.val from rfl,localize]
  split
  · subst i
    rw [spin]
    rfl
  · rfl

variable (h : 2 ≤ n) (q : Mask n) (μ : ℝ)

theorem restriction (f : State n) (z : Position n) :
    device h q μ f (embed z) = H shift (test q) μ (restrict f) z := by
  let a := site z.1
  let d (i : Fin n) := f (embed z) - f (bond q i (embed z))
  have two : (∑ i, d i) = d a + d (back a) := by
    classical
    have b : a ≠ back a := Ne.symm (sep h a).1
    rw [← sum_subset (subset_univ ({a, back a} : Finset _)) (by
      intro i _ k
      simp only [mem_insert,mem_singleton,not_or] at k
      unfold d
      rw [inactive h q z i k.1 k.2]
      exact sub_self _)]
    rw [sum_pair b]
  have t : 2 * (base h q).H f (embed z) = ∑ i, d i := by
    simp only [Law.H,base,embed_zero,Nat.cast_zero,zero_mul,zero_add,Law.P,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold d
    ring
  rw [device,t,two]
  simp only [at_spin,sum_ite_eq',mem_univ,if_true,d,a,forward h,backward h]
  rfl

def extras (f : State n) : State n := fun x => if penalty x = 0 then 0 else f x

theorem away (f : State n) (x : Raw n) (t : penalty x ≠ 0) :
    device h q μ (extras f) x = device h q μ f x := by
  have move (i : Fin n) : extras f (bond q i x) = f (bond q i x) := by
    refine if_neg (fun k => t ?_)
    simpa only [back_bond h q i x] using valid_bond h q (bond q i x) i k
  have a : extras f x = f x := if_neg t
  have b (i : Fin n) : sense i (extras f) x = sense i f x := by
    rw [sense,sense,a]
    split
    · next k =>
      have m : penalty (invert i x) ≠ 0 := by
        intro r
        exact t (by simpa only [back_spin i x] using valid_spin (invert i x) i k r)
      rw [show extras f (invert i x) = f (invert i x) from if_neg m]
    · rfl
  simp only [device,Law.H,base,Law.P,a,b,move]

theorem sum_valid {X : Type*} [AddCommMonoid X] (g : Raw n → X)
    (k : ∀ x, penalty x ≠ 0 → g x = 0) :
    (∑ x, g x) = ∑ z, g (embed z) := by
  classical
  rw [← sum_subset (subset_univ (univ.image (embed (n := n)))) (by
    intro z _ he
    exact k z (fun hz => he (by simpa [eq_comm] using (clean z).mp hz))),
    sum_image distinct.injOn]

end ClockNetwork.Overlap.Book
