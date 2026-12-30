import ModularTime.Phases

/-! Inclusive, equally weighted grids with a common start and finish.
a,b are numbers of intervals, so the two list sizes are a+1,b+1.
z is the relative phase in one fine time step. This obstruction does
not need a modular generator. -/
namespace ModularTime.Grids
open Finset
noncomputable section

def cancelled (z : ℂ) (h n : ℕ) : Prop :=
  (∑ i ∈ range n, (z^h)^i) = 0

theorem roots {z : ℂ} {h n : ℕ} (hn : 0 < n) :
    cancelled z h n ↔ z^(h*n) = 1 ∧ z^h ≠ 1 := by
  unfold cancelled
  rw [pow_mul]
  have t := geom_sum_mul (z^h) n
  constructor
  · intro e
    rw [e, zero_mul] at t
    refine ⟨sub_eq_zero.mp t.symm, ?_⟩
    intro b
    exact (Nat.cast_ne_zero.mpr hn.ne' : (n:ℂ) ≠ 0) (by simpa [b] using e)
  · rintro ⟨e,u⟩
    rw [e, sub_self] at t
    exact (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr u)

theorem neighbour (m : ℕ) : m.Coprime (m + 1) := by
  rw [Nat.add_comm, Nat.coprime_add_self_right]
  exact Nat.coprime_one_right _

theorem periods {a b h k : ℕ} (hb : h ∣ b) (ha : k ∣ a) (p : h.Coprime k) :
    Nat.gcd (h*(a+1)) (k*(b+1)) = Nat.gcd (a+1) (b+1) := by
  have x := p.mul_right (Nat.Coprime.of_dvd_left hb (neighbour b))
  have y := Nat.Coprime.of_dvd_left ha (neighbour a)
  rw [x.gcd_mul_left_cancel, Nat.gcd_comm, y.gcd_mul_left_cancel, Nat.gcd_comm]

theorem both {z : ℂ} {a b h k : ℕ} (hb : h ∣ b) (ha : k ∣ a) (p : h.Coprime k) :
    cancelled z h (a+1) ∧ cancelled z k (b+1) ↔
    z ^ Nat.gcd (a+1) (b+1) = 1 ∧ z ≠ 1 := by
  rw [roots (by omega), roots (by omega)]
  constructor
  · rintro ⟨⟨x,u⟩,⟨y,_⟩⟩
    exact ⟨(periods hb ha p) ▸ pow_gcd_eq_one z x y, fun e => u (by rw [e,one_pow])⟩
  · rintro ⟨w,ne⟩
    have d := orderOf_dvd_of_pow_eq_one w
    have m := dvd_trans d (Nat.gcd_dvd_left (a+1) (b+1))
    have n := dvd_trans d (Nat.gcd_dvd_right (a+1) (b+1))
    have s := orderOf_dvd_iff_pow_eq_one.mp m
    have t := orderOf_dvd_iff_pow_eq_one.mp n
    have x := Nat.Coprime.of_dvd_left hb (neighbour b)
    have y := Nat.Coprime.of_dvd_left ha (neighbour a)
    refine ⟨⟨orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_right m _), ?_⟩,
      ⟨orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_right n _), ?_⟩⟩
    · intro v
      exact ne (by simpa [x.gcd_eq_one] using pow_gcd_eq_one z v t)
    · intro v
      exact ne (by simpa [y.gcd_eq_one] using pow_gcd_eq_one z v s)

theorem common {a b : ℕ} (pa : 0 < a) (pb : 0 < b) (z : ℂ) :
    let h := b / Nat.gcd a b
    let k := a / Nat.gcd a b
    0 < Nat.lcm a b ∧ a*h = Nat.lcm a b ∧ b*k = Nat.lcm a b ∧
    (cancelled z h (a+1) ∧ cancelled z k (b+1) ↔
      z^Nat.gcd (a+1) (b+1) = 1 ∧ z ≠ 1) := by
  have pg := Nat.gcd_pos_of_pos_left b pa
  have u := Nat.gcd_dvd_left a b
  have v := Nat.gcd_dvd_right a b
  refine ⟨Nat.lcm_pos pa pb,?_,?_,both (Nat.div_dvd_of_dvd v) (Nat.div_dvd_of_dvd u)
    (Nat.coprime_div_gcd_div_gcd pg).symm⟩
  · apply Nat.eq_of_mul_eq_mul_left pg
    rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' v]
  · apply Nat.eq_of_mul_eq_mul_left pg
    rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' u, mul_comm]

/-- No nonconstant matrix entry can be hidden by both averaging rules
when the list sizes are coprime. This includes midpoint refinement. -/
theorem obstruction {a b : ℕ} (pa : 0 < a) (pb : 0 < b)
    (c : (a+1).Coprime (b+1)) (z x : ℂ)
    (u : ∑ i ∈ range (a+1), (z^(b / Nat.gcd a b))^i * x = 0)
    (v : ∑ i ∈ range (b+1), (z^(a / Nat.gcd a b))^i * x = 0) : x = 0 := by
  by_contra ne
  rw [← sum_mul] at u v
  obtain ⟨w,h⟩ := (common pa pb z).2.2.2.mp
    ⟨(mul_eq_zero.mp u).resolve_right ne,(mul_eq_zero.mp v).resolve_right ne⟩
  exact h (by simpa [c.gcd_eq_one] using w)

end
end ModularTime.Grids
