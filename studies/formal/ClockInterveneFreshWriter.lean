import Formal.ClockInterveneFreshPlay

/-! Write a projective measurement into a neutral memory by a reversible interaction. The blank and uniform coherent inputs have different operational meanings. -/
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
variable [Fintype I] [AddCommGroup I] {u : Table I}

/-- Input (old memory, old label), output (record, new label). -/
def writer (u : Table I) : Table (I × I) :=
  fun x y => measure u x.2 y.2 (y.1 - x.1)

omit [Fintype I] in
theorem write_zero (u : Table I) (i k q : I) :
    writer u (0,i) (k,q) = measure u i q k := by simp [writer]

theorem reversible (f : Frame u) : Frame (writer u) := by
  constructor
  · rintro ⟨b,i⟩ ⟨c,j⟩
    rw [Fintype.sum_prod_type]
    simp only [writer,self_adjoint,projectors f,sub_right_inj]
    by_cases e : b = c
    · subst c
      have z := (Equiv.subRight b).sum_comp (measure u i j)
      rw [complete f] at z
      simpa [diagOne] using z
    simp [e,diagOne]
  · rintro ⟨k,q⟩ ⟨l,w⟩
    rw [Fintype.sum_prod_type]
    simp only [writer,self_adjoint]
    simp only [mul_comm (measure u _ q _) (measure u w _ _),projectors f,sub_left_inj]
    by_cases e : l = k
    · subst l
      have z := (Equiv.subLeft k).sum_comp (measure u w q)
      rw [complete f] at z
      simpa [diagOne,eq_comm] using z
    simp [e,Ne.symm e,diagOne]

/-- A uniform superposition of the pointer positions is fixed by every shift.
It leaves the switch unchanged, regardless of its entanglement elsewhere. -/
theorem transparent (f : Frame u) (i q k : I) :
    ∑ b, writer u (b,i) (k,q) = diagOne i q :=
  ((Equiv.subLeft k).sum_comp (measure u i q)).trans (complete f i q)

def joined (m : ℕ) : Table (Question m) :=
  fun i j => fourier m i.1 j.1 * fourier m i.2 j.2

theorem joint_basis (m : ℕ) [NeZero m] : Frame (joined m) := by
  have g (a b c d : Fin m) :
      diagOne a c * diagOne b d = diagOne (a,b) (c,d) := by
    by_cases e : a = c <;> simp [e,diagOne]
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩
    rw [← g,Fintype.sum_prod_type,← (basis m).rows a c,← (basis m).rows b d,
      Fintype.sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [joined]; ring
  · rintro ⟨a,b⟩ ⟨c,d⟩
    rw [← g,Fintype.sum_prod_type,← (basis m).cols a c,← (basis m).cols b d,
      Fintype.sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [joined]; ring

theorem joint_pair (m : ℕ) : measure (joined m) = pair m := by
  funext i q k
  simp only [measure,joined,map_mul,pair,both]
  ring

theorem local_writers [NeZero m] (i b k q : Question m) :
    writer (joined m) (b,i) (k,q) =
      writer (fourier m) (b.1,i.1) (k.1,q.1) *
      writer (fourier m) (b.2,i.2) (k.2,q.2) := by
  simp only [writer,joint_pair]
  rfl
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
