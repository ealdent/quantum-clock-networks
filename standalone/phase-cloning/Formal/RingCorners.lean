import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Ring Cost, §§2–3 and 5. Regular rows after removal of word phases and rescaling.
Two summands model the two values of a Bell index. Recovering the factorizations
from the protocol and passage to the stopping limit are external.
-/
namespace RingCorners

variable {K : Type*} [Field K]

def table (u v X Y : K) : Fin 4 → Fin 4 → K :=
  ![![u, 1, 1, 1], ![1, X, 1, X], ![1, 1, Y, Y], ![1, X, Y, v * X * Y]]

def TwoTerms (F : Fin 4 → Fin 4 → K) : Prop :=
  ∃ a b c d : Fin 4 → K, ∀ i j, F i j = a i * c j + b i * d j

def minor (F : Fin 4 → Fin 4 → K) (i j k l m n : Fin 4) : K :=
  F i l * (F j m * F k n - F j n * F k m) -
  F i m * (F j l * F k n - F j n * F k l) +
  F i n * (F j l * F k m - F j m * F k l)

theorem minor_zero {F : Fin 4 → Fin 4 → K} (h : TwoTerms F) (i j k l m n : Fin 4) :
    minor F i j k l m n = 0 := by
  obtain ⟨a, b, c, d, eq⟩ := h
  simp only [minor, eq]
  ring

/-- The regular corner amplitudes are forced up to exchanging the two words.
In the complex protocol r is √2. Only r ≠ 2 is needed. -/
theorem regular_row {u v X Y r : K} (nzX : X ≠ 0) (nzY : Y ≠ 0)
    (sum : u + v = r) (scale : r ≠ 1 + 1) (h : TwoTerms (table u v X Y)) :
    X = 1 ∧ Y = 1 ∧ ((u = 1 ∧ v = r - 1) ∨ (v = 1 ∧ u = r - 1)) := by
  have cut : -(X - 1) * (Y - 1) = 0 := by
    convert minor_zero h 0 1 2 1 2 3 using 1
    change _ = 1 * (1 * Y - X * Y) - 1 * (X * Y - X * 1) + 1 * (X * Y - 1 * 1)
    ring
  have lead := minor_zero h 0 1 2 0 1 2
  have tail := minor_zero h 1 2 3 1 2 3
  change u * (X * Y - 1 * 1) - 1 * (1 * Y - 1 * 1) + 1 * (1 * 1 - X * 1) = 0 at lead
  change X * (Y * (v*X*Y) - Y * Y) - 1 * (1 * (v*X*Y) - Y * X) +
    X * (1 * Y - Y * X) = 0 at tail
  have force (z : K) (nz : z ≠ 0) (l : (z - 1) * (u - 1) = 0)
      (t : z * (z - 1) * (v - 1) = 0) : z = 1 := by
    by_contra hz
    have hz' := sub_ne_zero.mpr hz
    have hu := sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left hz')
    have hv := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (mul_ne_zero nz hz'))
    exact scale (sum.symm.trans (by rw [hu, hv]))
  have both : X = 1 ∧ Y = 1 := by
    rcases mul_eq_zero.mp cut with hx | hy
    · have eq := sub_eq_zero.mp (neg_eq_zero.mp hx)
      subst X
      exact ⟨rfl, force Y nzY (by convert lead using 1; ring) (by convert tail using 1; ring)⟩
    · have eq := sub_eq_zero.mp hy
      subst Y
      exact ⟨force X nzX (by convert lead using 1; ring) (by convert tail using 1; ring), rfl⟩
  obtain ⟨rfl, rfl⟩ := both
  have prod : (u - 1) * (v - 1) = 0 := by
    convert minor_zero h 0 2 3 0 2 3 using 1
    change _ = u * (1 * (v*1*1) - 1 * 1) - 1 * (1 * (v*1*1) - 1 * 1) +
      1 * (1 * 1 - 1 * 1)
    ring
  refine ⟨rfl, rfl, ?_⟩
  rcases mul_eq_zero.mp prod with hu | hv
  · have eq := sub_eq_zero.mp hu
    exact Or.inl ⟨eq, eq_sub_of_add_eq (by rw [add_comm, ← eq, sum])⟩
  · have eq := sub_eq_zero.mp hv
    exact Or.inr ⟨eq, eq_sub_of_add_eq (by rw [← eq, sum])⟩

/-- The restriction admits regular rows. A rank check alone cannot rule them out. -/
theorem example_row (v : K) : TwoTerms (table 1 v 1 1) := by
  refine ⟨fun _ => 1, ![0,0,0,v-1], fun _ => 1, ![0,0,0,1], ?_⟩
  simp [Fin.forall_fin_succ, table]

/- In the two-leaf problem, freeze the column cd of the four-by-four table.
The row index ab now labels a two-by-two matrix A_t B_cd C_tᵀ. The endpoints
know t but the middle tensor B_cd does not. Only three columns are needed. -/
abbrev Block (K : Type*) := Fin 2 → Fin 2 → K

def contract (A B C : Block K) : Block K :=
  fun a b => ∑ i, ∑ j, A a i * B i j * C b j

def det2 (F : Block K) : K := F 0 0 * F 1 1 - F 0 1 * F 1 0

theorem det_contract (A B C : Block K) :
    det2 (contract A B C) = det2 A * det2 B * det2 C := by
  simp only [contract, det2, Fin.sum_univ_two]
  ring

/-- The determinants separate into a factor for t and one for cd.
The uncorrected t=1 column 00 has determinant zero. Thus at least one
of the two corrected columns has zero determinant too. -/
theorem two_leaf {u v X Y r : K} (nzX : X ≠ 0) (nzY : Y ≠ 0)
    (sum : u + v = r) (scale : r ≠ 1 + 1)
    (A₀ A₁ B₀₀ B₁₁ C₀ C₁ : Block K)
    (c₀₀ : contract A₀ B₀₀ C₀ = ![![u, 1], ![1, 1]])
    (c₁₀ : contract A₁ B₀₀ C₁ = ![![1, 1], ![1, 1]])
    (c₁₁ : contract A₁ B₁₁ C₁ = ![![1, Y], ![X, v * X * Y]]) :
    ((u = 1 ∧ v = r - 1) ∨ (v = 1 ∧ u = r - 1)) ∧ ¬ (u = 1 ∧ v = 1) := by
  have cross : det2 (contract A₀ B₀₀ C₀) * det2 (contract A₁ B₁₁ C₁) =
      det2 (contract A₁ B₀₀ C₁) * det2 (contract A₀ B₁₁ C₀) := by
    simp only [det_contract]
    ring
  rw [c₀₀, c₁₀, c₁₁] at cross
  change (u * 1 - 1 * 1) * (1 * (v * X * Y) - Y * X) =
    (1 * 1 - 1 * 1) * det2 (contract A₀ B₁₁ C₀) at cross
  have prod : (u - 1) * (v - 1) * X * Y = 0 := by
    rw [sub_self, zero_mul] at cross
    convert cross using 1
    ring
  have corner := (mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nzY)).resolve_right nzX
  refine ⟨?_, fun ⟨hu,hv⟩ => scale (sum.symm.trans (by rw [hu, hv]))⟩
  rcases mul_eq_zero.mp corner with hu | hv
  · have eq := sub_eq_zero.mp hu
    exact Or.inl ⟨eq, eq_sub_of_add_eq (by rw [add_comm, ← eq, sum])⟩
  · have eq := sub_eq_zero.mp hv
    exact Or.inr ⟨eq, eq_sub_of_add_eq (by rw [← eq, sum])⟩

/-- If the expected nonconstant weight is q, both constant words also have
expected weight q. Subtract the regular contribution and split the rest equally. -/
theorem dark_weight (q w : ℝ) (hq : 0 < q)
    (balance : (1 + (Real.sqrt 2 - 1)^2) * q + 2 * w = 2 * q) :
    w = (Real.sqrt 2 - 1) * q ∧ 0 < w := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have eq : w = (Real.sqrt 2 - 1) * q := by
    linarith only [balance, congrArg (· * q) hs]
  exact ⟨eq, eq.symm ▸ mul_pos (by nlinarith [Real.sqrt_nonneg 2]) hq⟩

end RingCorners
