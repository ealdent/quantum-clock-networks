import Formal.ClockInterveneFreshCriterion

/-! One rank-one projective measurement, retaining every outcome. Characterize exactly which measuring bases supply fresh labels. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable [Fintype I]

structure Frame (u : Table I) : Prop where
  rows : ∀ i j, ∑ k, u i k * conj (u j k) = diagOne i j
  cols : ∀ i j, ∑ k, u k i * conj (u k j) = diagOne i j

def unbiased (u : Table I) := ∀ k q, u k q * conj (u k q) = (Fintype.card I:ℂ)⁻¹

/-- One Lüders operator per outcome. Input, output and outcome indices, in that order. -/
def measure (u : Table I) : Send I I I :=
  fun i q k => conj (u k i) * u k q

variable {u : Table I}

theorem projectors (f : Frame u) (i q k l : I) :
    ∑ j, measure u i j k * measure u j q l =
      if k = l then measure u i q k else 0 := by
  calc
    _ = conj (u k i) * (∑ j, u k j * conj (u l j)) * u l q := by
      simp only [measure,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [f.rows]; by_cases e : k = l <;> simp [diagOne,e,measure]

omit [Fintype I] in
theorem self_adjoint (u : Table I) (i q k : I) :
    conj (measure u i q k) = measure u q i k := by
  simp [measure,mul_comm]

theorem complete (f : Frame u) (i q : I) : ∑ k, measure u i q k = diagOne i q := by
  simp only [measure,mul_comm (conj _) (u _ q),f.cols]
  simp [diagOne,eq_comm]

theorem valid_measure (f : Frame u) : Isometry (measure u) := by
  intro i j
  rw [sum_comm]
  simp only [self_adjoint,projectors f,if_true,complete f]

omit [Fintype I] in
theorem label (u : Table I) (i j q k : I) :
    measure u i q k * conj (measure u j q k) =
      (u k q * conj (u k q)) * (u k j * conj (u k i)) := by
  simp only [measure,map_mul,starRingEnd_self_apply]
  ring

theorem sufficient (f : Frame u) (b : unbiased u) : uniform (measure u) := by
  intro q i j
  simp only [label,b _ q,← mul_sum,f.cols]
  simp [diagOne,eq_comm]

theorem basis_input (f : Frame u) (k q : I) :
    ∑ i, u k i * measure u i q k = u k q := by
  simp only [measure,← mul_assoc,← sum_mul,f.rows,diagOne,if_true,one_mul]

theorem necessary (f : Frame u) (h : uniform (measure u)) : unbiased u := by
  intro k q
  have z (j : I) : u k q * conj (u k q) * u k j = (Fintype.card I:ℂ)⁻¹ * u k j := by
    have g := congrArg (fun v : I → ℂ => ∑ i, u k i * v i) (funext (fun i => h q i j))
    dsimp only at g
    rw [show (∑ i, u k i * ((Fintype.card I:ℂ)⁻¹ * diagOne i j)) =
        (Fintype.card I:ℂ)⁻¹ * u k j by simp [diagOne,mul_comm]] at g
    rw [← g]
    simp only [label,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ l, (u l q * conj (u l q)) * u l j * (∑ i, u k i * conj (u l i)) := by
        simp [f.rows,diagOne,mul_comm]
      _ = _ := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  by_contra w
  have a (j : I) : u k j = 0 := (mul_eq_zero.mp
    (show (u k q * conj (u k q) - (Fintype.card I:ℂ)⁻¹) * u k j = 0 by
      rw [sub_mul,z,sub_self])).resolve_left (sub_ne_zero.mpr w)
  have r := f.rows k k
  simp [a,diagOne] at r

theorem basis_iff (f : Frame u) : uniform (measure u) ↔ unbiased u :=
  ⟨necessary f,sufficient f⟩
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
