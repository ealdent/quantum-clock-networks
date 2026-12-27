import Formal.ClockInterveneBellLine

/-! Exact threshold for commensurate two-line sources, and impossibility for irrational ratios even with arbitrary finite collective local comparisons. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Collective
open scoped Classical
variable {A B C D : Type}
namespace BellLine
variable {p q : ℝ} {n : ℕ}

def works (p q : ℝ) (n : ℕ) :=
  (repeatLaw (config p q) n).active (power n source) (power n source)

theorem resonance (hp : 0 < p) (hq : 0 < q) :
    works p q n ↔ ∃ k l : ℕ, 0 < k ∧ k ≤ n ∧ 0 < l ∧ l ≤ n ∧ k*p = l*q := by
  rw [works,meet]
  constructor
  · rintro ⟨w,h,g,d⟩
    obtain ⟨k,b,rfl⟩ := number h
    obtain ⟨l,c,t⟩ := number g
    change -(↑k*p,↑k*p) = (↑l*q,↑l*q) at t
    have eq : -(↑k*p) = (↑l*q:ℝ) := congrArg Prod.fst t
    change (k:ℝ)*p+(k:ℝ)*p ≠ 0 at d
    have a : k ≠ 0 := fun m => d (by simp [m])
    have z : l ≠ 0 := by
      intro m
      rw [m,Int.cast_zero,zero_mul] at eq
      apply d
      linarith
    refine ⟨k.natAbs,l.natAbs,by omega,b,by omega,c,?_⟩
    have r := congrArg abs eq
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq] at r
    simpa only [Int.cast_natAbs,Int.cast_abs] using r
  rintro ⟨k,l,a,b,c,d,e⟩
  refine ⟨_,use p b,?_,?_⟩
  · rw [e]
    exact reverse normalized.gram (use q d)
  change (k:ℝ)*p+(k:ℝ)*p ≠ 0
  positivity

theorem exact_count {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : Nat.Coprime a b)
    {s : ℝ} (hs : 0 < s) :
    works (a*s) (b*s) n ↔ max a b ≤ n := by
  rw [resonance (by positivity) (by positivity)]
  constructor
  · rintro ⟨k,l,r,v,t,w,e⟩
    rw [← mul_assoc,← mul_assoc] at e
    have eq : k*a = l*b := by exact_mod_cast mul_right_cancel₀ hs.ne' e
    have f : a ∣ l := u.dvd_of_dvd_mul_right (by rw [← eq]; exact Nat.dvd_mul_left _ _)
    have g : b ∣ k := u.symm.dvd_of_dvd_mul_right (by rw [eq]; exact Nat.dvd_mul_left _ _)
    exact max_le ((Nat.le_of_dvd t f).trans w) ((Nat.le_of_dvd r g).trans v)
  intro h
  exact ⟨b,a,hb,(le_max_right _ _).trans h,ha,(le_max_left _ _).trans h,by ring⟩

theorem no_match (hp : 0 < p) (hq : 0 < q)
    (irr : ∀ z : ℚ, (z:ℝ) ≠ p/q) (n : ℕ) : ¬ works p q n := by
  intro g
  obtain ⟨k,l,u,_,_,_,m⟩ := (resonance hp hq).mp g
  apply irr ((l:ℚ)/k)
  push_cast
  exact (div_eq_div_iff (by positivity) hq.ne').mpr (by linarith)

theorem example_three :
    (∀ n, works 2 3 n ↔ 3 ≤ n) ∧ (∀ n, works 2 1 n ↔ 2 ≤ n) := by
  constructor <;> intro n
  · simpa using (exact_count (a := 2) (b := 3) (by decide) (by decide)
      (by decide) (s := 1) (by norm_num) (n := n))
  simpa using (exact_count (a := 2) (b := 1) (by decide) (by decide)
      (by decide) (s := 1) (by norm_num) (n := n))

end BellLine
end Collective

end ClockNetwork.Intervene.Visibility
