import Formal.ClockInterveneObservable

/-! A fixed Hamiltonian and a fixed report observable. Stationarity alone
forces a fair answer parity, including when Bob's report selects one of
the two questions. No independence of the stationary state from the
questions and no ground-state assumption enter this obstruction. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open scoped ComplexConjugate
open StillGround StillModel StillModel.Site Finset

/-- The nine-site Hamiltonian is real symmetric, so this is [H,ρ] = 0.
We require neither positivity nor an energy cutoff for the identity. -/
def Stationary (ρ : Kernel) := ∀ x y, comm ρ x y = 0

def inner (ρ M : Kernel) := ∑ x, ∑ y, conj (ρ x y) * M x y

theorem transfer (ρ M : Kernel) : inner ρ (comm M) = inner (comm ρ) M := by
  have h₁ : (∑ x, ∑ y, conj (ρ x y) * H polynomial enabled (fun z => M z y) x) =
      ∑ x, ∑ y, conj (H polynomial enabled (fun z => ρ z y) x) * M x y := by
    rw [sum_comm, sum_comm (f := fun x y =>
      conj (H polynomial enabled (fun z => ρ z y) x) * M x y)]
    exact sum_congr rfl fun y _ => hermitian_H polynomial enabled
      (fun z => ρ z y) (fun z => M z y) stable
  have h₂ : (∑ x, ∑ y, conj (ρ x y) * H polynomial enabled (M x) y) =
      ∑ x, ∑ y, conj (H polynomial enabled (ρ x) y) * M x y :=
    sum_congr rfl fun x _ => hermitian_H polynomial enabled (ρ x) (M x) stable
  simp only [inner, comm, map_sub, mul_sub, sub_mul, sum_sub_distrib, h₁,h₂]

theorem zero_comm {ρ : Kernel} (h : Stationary ρ) (M : Kernel) :
    inner ρ (comm M) = 0 := by
  rw [transfer]
  simp [inner, show ∀ x y, comm ρ x y = 0 from h]

theorem zero_route {ρ : Kernel} (h : Stationary ρ) (d e : Bool) :
    ∑ x, (if x D = d then ρ x (reflectBits e x) else 0) = 0 := by
  have z := zero_comm h (transform (witness d e))
  let c : ℂ := 28764 * sign (d && e)
  have c0 : c ≠ 0 := by unfold c sign; split <;> norm_num
  have m : c * inner ρ (observable d e) = 0 := by
    rw [← z]
    simp only [inner, Finset.mul_sum, identity]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold c; ring
  have k := (mul_eq_zero.mp m).resolve_left c0
  have k' : (∑ x, if x D = d then conj (ρ x (reflectBits e x)) else 0) = 0 := by
    simpa [inner, observable, ite_and] using k
  simpa [map_sum, apply_ite (⇑(conj : ℂ →+* ℂ))] using congrArg (⇑(conj : ℂ →+* ℂ)) k'

/-- In the physical basis these are the Pauli strings X₁ X₂ and
X₁ X₂ X_B, where the subscripts 1 and 2 refer to the answer sites. -/
theorem zero_strings {ρ : Kernel} (h : Stationary ρ) (e : Bool) :
    (∑ x, ρ x (reflectBits e x)) = 0 := by
  rw [← add_zero (0 : ℂ)]
  conv_rhs => lhs; rw [← zero_route h false e]
  conv_rhs => rhs; rw [← zero_route h true e]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by cases x D <;> simp

def normalized (ρ : Kernel) := (∑ x, ρ x x) = 1

/-- Matrix of the accepting projector on two answers and, only for
unequal questions, Bob. All other registers are ignored. -/
def accept (i j : Bool) : Kernel := fun x y =>
  ((if y = x then 1 else 0) +
    sign i * (if y = reflectBits (i ^^ j) x then 1 else 0)) / 2

def born (ρ F : Kernel) := ∑ x, ∑ y, ρ x y * F y x

theorem involution (e : Bool) (x : Bits) :
    reflectBits e (reflectBits e x) = x := by
  funext i
  cases i <;> simp [reflectBits]

theorem flip_eq (e : Bool) (x y : Bits) :
    x = reflectBits e y ↔ y = reflectBits e x := by
  constructor <;> rintro rfl <;> rw [involution]

theorem parity_rate (ρ : Kernel) (i j : Bool) :
    born ρ (accept i j) =
      ((∑ x, ρ x x) + sign i * (∑ x, ρ x (reflectBits (i ^^ j) x))) / 2 := by
  unfold born
  rw [mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [accept, flip_eq (i ^^ j) x, div_eq_mul_inv, ← mul_assoc, mul_add,
    sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero]
  simp
  ring

/-- A sharp obstruction on the actual nine-site law. Applies separately
to every stationary output, even after a setting-dependent operation. -/
theorem stationary_half {ρ : Kernel} (h : Stationary ρ) (n : normalized ρ) (i j : Bool) :
    born ρ (accept i j) = 1/2 := by
  rw [parity_rate,zero_strings h,n,mul_zero,add_zero]

end ClockNetwork.Intervene.Relay
