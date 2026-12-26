import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! A positive operator for a finite set of local constraints. A rule
is an undirected identification of amplitudes, never a time step. -/
noncomputable section
namespace ClockNetwork.Resident

structure Law (D L : Type) where
  cost : D → ℕ
  move : L → D → D
  twice : ∀ i, Function.Involutive (move i)

namespace Law
open ComplexConjugate Finset

variable {D L : Type} (A : Law D L)

def P (i : L) (f : D → ℂ) (x : D) := (f x - f (A.move i x)) / 2

theorem projector (i : L) (f : D → ℂ) : A.P i (A.P i f) = A.P i f := by
  funext x
  simp only [P, A.twice i x]
  ring

def perm (i : L) : D ≃ D := ⟨A.move i,A.move i,A.twice i,A.twice i⟩

def Fit (f : D → ℂ) :=
  (∀ x, A.cost x ≠ 0 → f x = 0) ∧ ∀ i x, f (A.move i x) = f x

variable [Fintype D]

def inner (f g : D → ℂ) : ℂ := ∑ x, conj (f x) * g x
def mass (f : D → ℂ) : ℝ := ∑ x, Complex.normSq (f x)

theorem norm (f : D → ℂ) : inner f f = (mass f : ℂ) := by
  simp [inner, mass, Complex.normSq_eq_conj_mul_self]

theorem positive_mass (f : D → ℂ) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem zero_mass (f : D → ℂ) : mass f = 0 ↔ f = 0 := by
  rw [mass, sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp [funext_iff]

theorem symmetry (i : L) (f g : D → ℂ) : inner f (A.P i g) = inner (A.P i f) g := by
  have aux : ∑ x, conj (f x) * g (A.move i x) = ∑ x, conj (f (A.move i x)) * g x := by
    rw [← Equiv.sum_comp (A.perm i) (fun x => conj (f (A.move i x)) * g x)]
    simp only [perm, Equiv.coe_fn_mk, A.twice i _]
  simp only [inner, P, map_div₀, map_sub, map_ofNat, mul_div_assoc', div_mul_eq_mul_div,
    mul_sub, sub_mul]
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib]
  rw [aux]

variable [Fintype L]

def H (f : D → ℂ) (x : D) : ℂ := A.cost x * f x + ∑ i, A.P i f x
def energy (f : D → ℂ) := (inner f (A.H f)).re

theorem expand (f g : D → ℂ) : inner f (A.H g) =
    (∑ x, conj (f x) * (A.cost x * g x)) + ∑ i, inner f (A.P i g) := by
  simp only [inner, H, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset D)) (t := (univ : Finset L))]

theorem hermitian (f g : D → ℂ) : inner f (A.H g) = inner (A.H f) g := by
  rw [A.expand]
  simp_rw [A.symmetry]
  simp only [inner, H, map_add, map_mul, map_natCast, map_sum, add_mul, sum_mul, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset L)) (t := (univ : Finset D))]
  congr 1
  exact sum_congr rfl fun x _ => by ring

theorem energy_eq (f : D → ℂ) :
    A.energy f = (∑ x, (A.cost x : ℝ) * Complex.normSq (f x)) + ∑ i, mass (A.P i f) := by
  rw [energy, A.expand, Complex.add_re, Complex.re_sum, Complex.re_sum]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    rw [← Complex.ofReal_re ((A.cost x : ℝ) * _), Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.normSq_eq_conj_mul_self]
    congr 1
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_re (mass _), ← norm, ← A.symmetry, A.projector]

theorem positive (f : D → ℂ) : 0 ≤ A.energy f := by
  rw [A.energy_eq]
  exact add_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
    (sum_nonneg fun _ _ => positive_mass _)

theorem energy_zero (f : D → ℂ) : A.energy f = 0 ↔ A.Fit f := by
  rw [A.energy_eq, add_eq_zero_iff_of_nonneg
      (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
      (sum_nonneg fun _ _ => positive_mass _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)),
    sum_eq_zero_iff_of_nonneg (fun _ _ => positive_mass _)]
  simp only [Fit, mem_univ, forall_true_left, zero_mass, mul_eq_zero, Nat.cast_eq_zero,
    Complex.normSq_eq_zero, funext_iff, P, Pi.zero_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero,
    or_false, sub_eq_zero]
  exact and_congr (forall_congr' fun _ => or_iff_not_imp_left)
    (forall_congr' fun _ => forall_congr' fun _ => eq_comm)

theorem kernel (f : D → ℂ) : A.H f = 0 ↔ A.Fit f := by
  constructor
  · intro h
    apply (A.energy_zero f).mp
    simp [energy, h, inner]
  · rintro ⟨u,v⟩
    funext x
    by_cases h : A.cost x = 0
    · simp [H, P, v, h]
    · simp [H, P, v, u x h]

end Law
end ClockNetwork.Resident
