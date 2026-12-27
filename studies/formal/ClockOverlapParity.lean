import Formal.ClockOverlapPorts

/-! The only obstruction to aligning binary records on one loop.
Reversing either local naming convention has no observable effect. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset
variable {V : Type}

def sign (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl
@[simp] theorem sign_pair (b : Bool) : sign b * sign b = 1 := by cases b <;> simp
@[simp] theorem norm_sign (b : Bool) : Complex.normSq (sign b) = 1 := by cases b <;> simp
theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> simp

def rename (e : V ≃ V) (s g : V → Bool) (v : V) := s v ^^ g v ^^ g (e v)
def marks (g : V → Bool) : V × Bool ≃ V × Bool where
  toFun x := (x.1,x.2 ^^ g x.1)
  invFun x := (x.1,x.2 ^^ g x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem same_graph (e : V ≃ V) (s g : V → Bool) (x : V × Bool) :
    marks g (join e s x) = join e (rename e s g) (marks g x) := by
  simp [marks,join,mate,rename,Bool.xor_left_comm,Bool.xor_comm]

variable [Fintype V]
def loop (s : V → Bool) := ∏ v, sign (s v)

theorem loop_sq (s : V → Bool) : loop s * loop s = 1 := by
  simp only [loop,← prod_mul_distrib,sign_pair,prod_const_one]

theorem alternatives (s : V → Bool) : loop s = 1 ∨ loop s = -1 := by
  have h : (loop s - 1) * (loop s + 1) = 0 := by
    linear_combination loop_sq s
  simpa [sub_eq_zero,add_eq_zero_iff_eq_neg] using mul_eq_zero.mp h

theorem unchanged (e : V ≃ V) (s g : V → Bool) : loop (rename e s g) = loop s := by
  simp only [loop,rename,sign_xor,prod_mul_distrib]
  rw [Equiv.prod_comp e (fun v => sign (g v)),mul_assoc,← prod_mul_distrib]
  simp

theorem forced {e : V ≃ V} {s g : V → Bool} (h : Fits e s g) : loop s = 1 := by
  rw [← unchanged e s g]
  have z (v : V) : rename e s g v = false := by
    rw [rename,h v]; cases g v <;> cases s v <;> rfl
  simp [loop,z]

/-- Leave one port untested. The residual mismatch there is the
entire loop sign, regardless of which naming g was used. -/
theorem residual (e : V ≃ V) (s g : V → Bool) (a : V)
    (h : ∀ v, v ≠ a → g (e v) = (g v ^^ s v)) :
    loop s = sign (rename e s g a) := by
  rw [← unchanged e s g,loop,prod_eq_single a]
  · intro v _ ne
    rw [rename,h v ne]
    cases g v <;> cases s v <;> rfl
  · simp

theorem close (e : V ≃ V) (s g : V → Bool) (a : V) (ok : loop s = 1)
    (h : ∀ v, v ≠ a → g (e v) = (g v ^^ s v)) : Fits e s g := by
  intro v
  by_cases n : v = a
  · subst v
    rw [residual e s g a h,rename] at ok
    cases b : g (e a) <;> cases c : g a <;> cases d : s a <;>
      first | rfl | norm_num [b,c,d] at ok
  · exact h v n

end ClockNetwork.Overlap
