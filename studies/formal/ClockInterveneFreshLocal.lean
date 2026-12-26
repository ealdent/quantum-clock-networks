import Formal.ClockInterveneFreshBasis
import Formal.ClockInterveneLadder

/-! Mutually unbiased projective measurements at both sites. Any finite switch size is allowed. The register and the outcome record have zero Hamiltonians. -/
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
def fourier (m : ℕ) : Table (Fin m) := fun i j => amp (Fin m) * Ladder.χ i j

theorem flat (m : ℕ) : unbiased (fourier m) := by
  intro k q
  simp only [fourier,map_mul]
  rw [mul_mul_mul_comm,norm_amp,Ladder.χ,Ladder.powers,Ladder.unit,mul_one]

theorem basis (m : ℕ) [NeZero m] : Frame (fourier m) := by
  have u (i j : Fin m) : ∑ q, fourier m i q * conj (fourier m j q) = diagOne i j := by
    have e : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    simp only [fourier,map_mul,mul_mul_mul_comm (amp _) _ (conj (amp _)),norm_amp,
      ← mul_sum,Ladder.orthogonality,Fintype.card_fin]
    rw [← mul_assoc,inv_mul_cancel₀ e,one_mul]
  refine ⟨u,fun i j => ?_⟩
  rw [← u]
  exact sum_congr rfl fun q _ => by
    simp only [fourier,Ladder.reflect q i,Ladder.reflect q j]

def both (V : Send I I D) (W : Send J J L) : Send (I × J) (I × J) (D × L) :=
  fun x y k => V x.1 y.1 k.1 * W x.2 y.2 k.2

variable [Fintype I] [Fintype J] [Fintype D] [Fintype L]

theorem two {V : Send I I D} {W : Send J J L} (v : uniform V) (w : uniform W) :
    uniform (both V W) := by
  intro q i j
  have e : (∑ d, V i.1 q.1 d * conj (V j.1 q.1 d)) *
      (∑ l, W i.2 q.2 l * conj (W j.2 q.2 l)) =
      (Fintype.card (I × J):ℂ)⁻¹ * diagOne i j := by
    rw [v,w,Fintype.card_prod,Nat.cast_mul,mul_inv]
    by_cases a : i.1 = j.1 <;> simp [diagOne,Prod.ext_iff,a]
  rw [← e,Fintype.sum_prod_type]
  simp only [both,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def pair (m : ℕ) := both (measure (fourier m)) (measure (fourier m))

theorem settles (m : ℕ) [NeZero m] : uniform (pair m) :=
  two (sufficient (basis m) (flat m)) (sufficient (basis m) (flat m))

theorem conserving (m : ℕ) : Conserves 0 0 0 (pair m) := fun _ _ _ _ => by simp

theorem paid [NeZero m] :
    Isometry (pair m) ∧ uniform (pair m) ∧
      (∀ (V : Send (Question m) (Question m) D), uniform V → m*m ≤ Fintype.card D) := by
  refine ⟨physical (settles m),settles m,fun V h => ?_⟩
  simpa [Question] using cost h
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
