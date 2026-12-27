import Formal.ClockInterveneLift

/-! The signed operator equation in the physical coordinates. The observable
flips both answer bits, and optionally Bob's, on one value of the route. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillGround StillModel StillModel.Site Finset

abbrev Kernel := Bits → Bits → ℂ

def reflectBits (e : Bool) (x : Bits) : Bits
  | B => x B ^^ e
  | A₁ => !x A₁
  | A₂ => !x A₂
  | s => x s

theorem detector_event (d e : Bool) (x y : Bits) :
    (idle d e x y = true ∧ x (source d) = y (source d) ∧
      (!(core d x).1 && (core d y == left (right (core d x)))) = true) ↔
    x D = d ∧ y = reflectBits e x := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a,b,c,h⟩
    cases d <;> simp [idle, core, source, left, right, Prod.mk.injEq] at a b c h
    all_goals
      refine ⟨c,?_⟩
      funext s
      cases s <;> simp [reflectBits] <;> grind
  · rintro ⟨a,rfl⟩
    cases d <;> simp [core, source, idle, left, right, reflectBits, a]

theorem unsigned (d e : Bool) (x y : Bits) :
    difference (witness d e) x y =
      if x D = d ∧ y = reflectBits e x then
        57528 * (if x (source d) then -1 else 1) else 0 := by
  simp only [lifted, ← detector_event]
  unfold detected matchBoth
  split_ifs <;> first | ring1 | simp_all

theorem change_sign (e : Bool) (x : Bits) :
    sign (polynomial x) * sign (polynomial (reflectBits e x)) =
    sign (x (source (x D))) * sign (x D && e) := by
  rw [← sign_xor, ← sign_xor]
  congr 1
  unfold polynomial
  cases h : x D <;> simp [reflectBits, h, source]
  · cases x X₁ <;> cases x A₂ <;> rfl
  · cases x B <;> cases x X₂ <;> cases x A₁ <;> cases e <;>
      cases x K <;> cases x Q <;> cases x W <;> rfl

def transform (f : Bits → Bits → ℤ) : Kernel :=
  fun x y => (sign (polynomial x) * sign (polynomial y)) * (f x y : ℂ)

def comm (f : Kernel) : Kernel := fun x y =>
  H polynomial enabled (fun z => f z y) x - H polynomial enabled (f x) y

theorem term_jump (i : Site) (x : Bits) (f : Vector) :
    2 * P polynomial enabled i f x =
    f x - sign (polynomial x) * sign (polynomial (jump i x)) * f (jump i x) := by
  by_cases h : enabled i x = true
  · simp only [P, G, h, if_true, S, phase, jump]; ring
  simp [P, G, h, jump, sign_sq]

theorem conjugate_diff (f : Bits → Bits → ℤ) (x y : Bits) :
    2 * comm (transform f) x y = transform (difference f) x y := by
  simp only [comm, H, mul_sub, Finset.mul_sum, ← sum_sub_distrib,
    transform, difference, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [term_jump, term_jump, contribution, Int.cast_sub]
  simp only [transform]
  generalize polynomial x = a
  generalize polynomial y = b
  generalize polynomial (jump i x) = c
  generalize polynomial (jump i y) = e
  have sc := sign_sq c
  have se := sign_sq e
  rw [show sign a * sign c * (sign c * sign b * (f (jump i x) y : ℂ)) =
      sign a * sign b * (f (jump i x) y : ℂ) by
        linear_combination sign a * sign b * (f (jump i x) y : ℂ) * sc,
    show sign b * sign e * (sign a * sign e * (f x (jump i y) : ℂ)) =
      sign a * sign b * (f x (jump i y) : ℂ) by
        linear_combination sign a * sign b * (f x (jump i y) : ℂ) * se]
  ring

def observable (d e : Bool) : Kernel := fun x y =>
  if x D = d ∧ y = reflectBits e x then 1 else 0

/-- Exact operator equation. No spectral assumption and no inversion at
a degenerate eigenvalue is needed. -/
theorem identity (d e : Bool) (x y : Bits) :
    comm (transform (witness d e)) x y =
      28764 * sign (d && e) * observable d e x y := by
  have h := conjugate_diff (witness d e) x y
  rw [transform, unsigned] at h
  rw [observable]
  split
  · next g =>
      rw [if_pos g] at h
      obtain ⟨hd,rfl⟩ := g
      rw [change_sign, hd] at h
      cases k : x (source d) <;> simp [sign, k] at h ⊢ <;> split_ifs at * <;> linear_combination h/2
  · next g =>
      rw [if_neg g, Int.cast_zero, mul_zero] at h
      rw [mul_zero]
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end ClockNetwork.Intervene.Relay
