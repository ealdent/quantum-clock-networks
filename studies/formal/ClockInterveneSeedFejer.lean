import Formal.ClockInterveneSeedRelation

/-! A sampled Fejér kernel. On a length 2m−1 block the peak strictly outweighs the sum of all other samples, independently of the block's starting point when it contains a peak. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
open Ladder

def span (m : ℕ) := m+m-1

instance size [NeZero m] : NeZero (span m) := ⟨by have := NeZero.pos m; unfold span; omega⟩

def step (m : ℕ) := 2 / (span m:ℝ)
def peak (m n : ℕ) := ‖∑ j : Fin m, mode (span m) j.val ^ n‖^2 / (m:ℝ)^4

variable [NeZero m]

theorem peak_at : peak m (span m) = 1/(m:ℝ)^2 := by
  have h : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [peak,cycles,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Complex.norm_natCast]
  field_simp

def pad (i : Fin m) : Fin (span m) := ⟨i.val,by unfold span; omega⟩

theorem waves (n : ℕ) (a b : Fin m) :
    ∑ i : Fin (span m), (mode (span m) a.val) ^ (n+i.val) *
      conj (mode (span m) b.val ^ (n+i.val)) =
        (span m:ℂ) * diagOne a b := by
  let z := mode (span m) a.val
  let w := mode (span m) b.val
  calc
    _ = z^n * conj (w^n) * ∑ i, χ (pad a) i * conj (χ (pad b) i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [pad,χ,pow_add,map_mul,z,w]; ring
    _ = _ := by
      rw [orthogonality]
      by_cases h : a = b
      · subst b
        simp [z,w,powers,Ladder.unit,diagOne]
      have g : pad a ≠ pad b := fun e => h (Fin.ext (congrArg (@Fin.val (span m)) e))
      simp [diagOne,h,g]

theorem energy (n : ℕ) : ∑ i : Fin (span m), peak m (n+i.val) =
    (span m:ℝ) / (m:ℝ)^3 := by
  have a : ∑ i : Fin (span m),
      (∑ j : Fin m, mode (span m) j.val ^ (n+i.val)) *
      conj (∑ j : Fin m, mode (span m) j.val ^ (n+i.val)) = (m:ℂ) * (span m:ℂ) := by
    simp only [map_sum,Fintype.sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _ : Fin m, (span m:ℂ) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        simp only [waves]
        simp [diagOne]
      _ = _ := by simp
  simp only [mul_conj,normSq_eq_norm_sq,← ofReal_sum,← ofReal_natCast,← ofReal_mul,
    ofReal_inj] at a
  have h : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [peak,div_eq_mul_inv,← sum_mul,a]
  field_simp

theorem penalty {p : ℕ → ℝ} (h : relation (span m) p) (b : ∀ n, 0 ≤ p n)
    {ε : ℝ} (e : ∀ n, 0 < n → n < span m+span m → |p n - peak m n| ≤ ε) :
    1 / ((span m:ℝ) * (m:ℝ)^3) ≤ ε := by
  obtain ⟨j,g⟩ := necessary_bound h b e
  rw [peak_at,energy] at g
  have q : (m:ℝ) > 0 := by exact_mod_cast NeZero.pos m
  have l : (span m:ℝ) > 0 := by exact_mod_cast NeZero.pos _
  rw [div_le_iff₀ (by positivity : (span m:ℝ) * (m:ℝ)^3 > 0)]
  have c : (span m:ℝ) = (m:ℝ)+m-1 := by
    rw [span,Nat.cast_sub (by have := NeZero.pos m; omega),Nat.cast_add,Nat.cast_one]
  field_simp at g
  rw [c] at g ⊢
  linarith
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
