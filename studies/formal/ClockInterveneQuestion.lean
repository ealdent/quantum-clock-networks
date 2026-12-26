import Formal.ClockInterveneStationary
import Formal.ClockStillLimit

/-! Connect the operator test to the original, unconditional four-output
probabilities. Use Bob's first basis. No value of Charlie's bit is discarded. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site OrderLink StillLimit
open StillGround (sign sign_xor)

def ask (i j : Bool) : Event :=
  fun b _ a => (a.1 ^^ a.2) == (if b then j else i)

theorem question_rule (i j b a u : Bool) :
    ask i j b false (a,u) =
      ((a ^^ u ^^ (b && (i ^^ j))) == i) := by
  cases i <;> cases j <;> cases b <;> cases a <;> cases u <;> rfl

/-- Product X-basis eigenfunction on Bob and the two answer sites.
An arbitrary amplitude on the six remaining registers is allowed. -/
def mode (b a u : Bool) (f : Bits → ℂ) (x : Bits) :=
  sign ((b && x B) ^^ (a && x A₁) ^^ (u && x A₂)) * f x

theorem flip_mode (b a u e : Bool) (f : Bits → ℂ)
    (h : ∀ x, f (reflectBits e x) = f x) (x : Bits) :
    mode b a u f (reflectBits e x) =
      sign (a ^^ u ^^ (b && e)) * mode b a u f x := by
  rw [mode,h,mode,← mul_assoc, ← sign_xor]
  congr 2
  simp only [reflectBits]
  cases b <;> cases a <;> cases u <;> cases e <;> cases x B <;>
    cases x A₁ <;> cases x A₂ <;> rfl

/-- The accepting projector is exactly the coarse graining of these
physical X measurements. The products of the three eigenbases span. -/
theorem read_mode (i j b a u : Bool) (f : Bits → ℂ)
    (h : ∀ e x, f (reflectBits e x) = f x) (x : Bits) :
    (∑ y, accept i j x y * mode b a u f y) =
      if ask i j b false (a,u) then mode b a u f x else 0 := by
  simp only [accept, div_eq_mul_inv, add_mul,
    mul_assoc (sign i), ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, flip_mode b a u _ f (h _), question_rule]
  cases i <;> cases j <;> cases b <;> cases a <;> cases u <;>
    norm_num [sign] <;> ring

theorem target_hit (v r s : ℝ) (i j z : Bool) :
    mass (OrderEcho.probability v r s) i j false z (ask i j) = 1 := by
  cases i <;> cases j <;>
    simp [mass, ask, OrderEcho.probability, OrderEcho.route, OrderEcho.firstLab,
      OrderEcho.secondLab, OrderEcho.effect, OrderEcho.sign] <;> ring

/-- A single event separates each input pair. The output can even be
prepared afresh for that pair. It must be stationary at the readout. -/
theorem half_gap (v r s : ℝ) (i j z : Bool) {ρ : Kernel}
    (fixed : Stationary ρ) (n : normalized ρ) :
    mass (OrderEcho.probability v r s) i j false z (ask i j) -
      (born ρ (accept i j)).re = 1/2 := by
  rw [target_hit, stationary_half fixed n]
  norm_num

theorem table_floor (v r s : ℝ) {P : Law} {ε : ℝ} (near : Within P
    (OrderEcho.probability v r s) ε) (i j z : Bool) {ρ : Kernel}
    (fixed : Stationary ρ) (n : normalized ρ)
    (readout : mass P i j false z (ask i j) = (born ρ (accept i j)).re) :
    1/2 ≤ ε := by
  have h := near i j false z (ask i j)
  rw [readout,abs_sub_comm,half_gap v r s i j z fixed n,abs_of_pos (by norm_num)] at h
  exact h

end ClockNetwork.Intervene.Relay
