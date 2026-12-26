import Formal.ClockInterveneFiniteOutside

/-! Fourier basis for an energy ladder of any positive length. The common phase increment is fixed by the experiment. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Ladder
open scoped Classical
variable {k m : ℕ}
def mode (k n : ℕ) := Pulse.wave (4*(n:ℝ)/k)

theorem cycles [NeZero k] (n : ℕ) : mode k n ^ k = 1 := by
  have a : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [mode,← raised,show (k:ℝ)*(4*n/k) = n*4 by field_simp,raised]
  have b : Pulse.wave 4 = 1 := by
    rw [Pulse.wave,show (Real.pi / 2 : ℂ) * I * ↑(4:ℝ) = 2*Real.pi*I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  rw [b,one_pow]

theorem powers (k i j : ℕ) : mode k i ^ j = mode k (i*j) := by
  rw [mode,mode,← raised,Nat.cast_mul]
  congr 1
  ring

theorem reduce [NeZero k] (n : ℕ) : mode k (n%k) = mode k n := by
  have b := congrArg (fun i => mode k 1 ^ i) (Nat.mod_add_div n k)
  dsimp only at b
  rw [pow_add,pow_mul,cycles,one_pow,mul_one,powers,powers,one_mul,one_mul] at b
  exact b

theorem separate_aux (i j : Fin k) (a : i.val < j.val) :
    mode k j.val ≠ mode k i.val := by
  have p : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have q : (i.val:ℝ) < j.val := by exact_mod_cast a
  have z : (j.val:ℝ) < k := by exact_mod_cast j.isLt
  have t : 4*(j.val:ℝ)/k - 4*(i.val:ℝ)/k < 4 := by
    rw [← sub_div,div_lt_iff₀ p]
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have b := short_turn (sub_pos.mpr (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left q (by norm_num : (0:ℝ) < 4)) p)) t
  unfold mode
  rw [← ratio] at b
  exact fun h => b (by rw [h,Pulse.wave_unit])

theorem modes (i j : Fin k) : mode k i.val = mode k j.val ↔ i = j := by
  constructor
  · intro h
    rcases lt_trichotomy i.val j.val with g|g|g
    · exact (separate_aux i j g h.symm).elim
    · exact Fin.ext g
    exact (separate_aux j i g h).elim
  rintro rfl
  rfl

theorem unit (k i : ℕ) : mode k i * conj (mode k i) = 1 := Pulse.wave_unit _

def χ (i j : Fin k) : ℂ := mode k i.val ^ j.val

theorem reflect (i j : Fin k) : χ i j = χ j i := by
  rw [χ,χ,powers,powers,Nat.mul_comm]

theorem orthogonality [NeZero k] (i j : Fin k) :
    ∑ a : Fin k, χ i a * conj (χ j a) = (k:ℂ) * diagOne i j := by
  by_cases e : i = j
  · subst j
    simp [χ,powers,unit,diagOne]
  let z := mode k i.val * conj (mode k j.val)
  have h : z ^ k = 1 := by unfold z; rw [mul_pow,← map_pow,cycles,cycles,map_one,mul_one]
  have u : z ≠ 1 := by
    intro w
    have p : conj (mode k j.val) ≠ 0 := right_ne_zero_of_mul_eq_one (unit _ _)
    exact e ((modes i j).mp (mul_right_cancel₀ p (w.trans (unit k j.val).symm)))
  have g : ∑ a ∈ range k, z^a = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul z k).trans (sub_eq_zero.mpr h))).resolve_right (sub_ne_zero.mpr u)
  rw [← Fin.sum_univ_eq_sum_range (fun a => z^a)] at g
  simpa [z,mul_pow,map_pow,χ,diagOne,e] using g
end Ladder
end Decision

end ClockNetwork.Intervene.Visibility
