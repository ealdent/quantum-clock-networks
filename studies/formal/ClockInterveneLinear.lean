import Formal.ClockInterveneTrace

/-! The same weighted inequality holds across independent lotteries over outside spectra and detector implementations. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Budget
open scoped Classical
open Bridge Harmonics
variable {m d l : ℕ}
/-- Entries only use the shared choices 1 through 2m−1. The weights
are the number of ordered pairs of indices giving that entry. -/
def grid (m : ℕ) (p : ℕ → ℝ) :=
  ∑ j : Fin m, ∑ i : Fin m, p (m-j.val+i.val)

def inequality (m d : ℕ) (p : ℕ → ℝ) : Prop :=
  (m:ℝ)^2 * p m ≤ (d:ℝ) * grid m p

/-- In particular this permits any fixed joint detector, with no
conservation assumption on the detector. -/
theorem fixed_phases {A Z : Type} [Fintype A] [Fintype Z] (H K : A → ℝ) (R : Z → ℝ)
    (t : ℝ) {r W : Table (A × Z)} (s : State r)
    (h : Invariant (sumLaw (fun x => H x + K x) R) r)
    (a : Positive W) (k : Fintype.card (Set.range (tone R t)) ≤ d) (m : ℕ) :
    inequality m d (Harmonics.chance H K t r W) := by
  obtain ⟨I,f,c,g⟩ := expansion H K R t s h a
  let z := tone R t
  unfold inequality grid
  simp only [g,mul_sum]
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  simp only [← mul_sum]
  exact (amplitude_bound z (c x) m).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) (by positivity))

theorem mix {I : Type} [Fintype I] (w : I → ℝ) (p : I → ℕ → ℝ)
    (k : ∀ i, 0 ≤ w i) (u : ∀ i, inequality m d (p i)) :
    inequality m d (fun n => ∑ i, w i * p i n) := by
  have v := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (u i) (k i)
  unfold inequality grid
  simp only [grid,mul_sum] at *
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [mul_left_comm (w _) ((d:ℝ)),mul_left_comm (w _) ((m:ℝ)^2)] at v
  exact v

theorem fixed_input {A Z : Type} [Fintype A] [Fintype Z] (H K : A → ℝ) (R : Z → ℝ)
    (t : ℝ) {r W : Table (A × Z)} (s : State r)
    (h : Invariant (sumLaw (fun x => H x + K x) R) r)
    (a : Positive W) (k : Fintype.card Z ≤ d) (m : ℕ) :
    inequality m d (Harmonics.chance H K t r W) :=
  fixed_phases H K R t s h a ((Fintype.card_range_le _).trans k) m

theorem grid_le {p : ℕ → ℝ} {δ : ℝ}
    (h : ∀ n, 0 < n → n < 2*m → n ≠ m → p n ≤ δ) :
    grid m p ≤ (m:ℝ) * (p m + ((m:ℝ)-1)*δ) := by
  unfold grid
  rw [show (m:ℝ) * (p m + ((m:ℝ)-1)*δ) =
    ∑ _ : Fin m, (p m + ((m:ℝ)-1)*δ) by simp [mul_add]]
  refine sum_le_sum fun j _ => ?_
  rw [← add_sum_erase _ _ (mem_univ j),Nat.sub_add_cancel j.isLt.le]
  apply add_le_add_left
  calc
    _ ≤ ∑ _ ∈ univ.erase j, δ := by
      apply sum_le_sum
      intro i e
      have u : i.val ≠ j.val := fun k => (mem_erase.mp e).1 (Fin.ext k)
      exact h _ (by omega) (by omega) (by omega)
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ j),
        card_univ,Fintype.card_fin,Nat.cast_sub (show 1 ≤ m from Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)),Nat.cast_one]

/-- No matter how the spectra are randomized, enough mass must remain
away from the peak. The hypothesis concerns only those other entries. -/
theorem contrast {p : ℕ → ℝ} (a : 0 < m) (v : inequality m d p) {δ : ℝ}
    (h : ∀ n, 0 < n → n < 2*m → n ≠ m → p n ≤ δ) :
    ((m:ℝ)-d)*p m ≤ d*((m:ℝ)-1)*δ := by
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
  have t := le_trans v (mul_le_mul_of_nonneg_left (grid_le h) (Nat.cast_nonneg _))
  linarith


def threshold (m d : ℕ) :=
  peak m * ((m:ℝ)-d) / (((m:ℝ)-d)+d*((m:ℝ)-1))

def agrees (m : ℕ) (p : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ n, n < 2*m → |p n - (if m ∣ n then peak m else 0)| ≤ δ

theorem obstruction {p : ℕ → ℝ} (k : d < m) (j : inequality m d p)
    {δ : ℝ} (v : agrees m p δ) : threshold m d ≤ δ := by
  have h (n : ℕ) (a : 0 < n) (b : n < 2*m) (u : n ≠ m) : p n ≤ δ := by
    have z : ¬ m ∣ n := by
      rintro ⟨w,rfl⟩
      rcases lt_trichotomy w 1 with q|q|q
      · rw [show w = 0 by omega,mul_zero] at a
        omega
      · simp [q] at u
      have g := Nat.mul_le_mul_left m (show 2 ≤ w by omega)
      omega
    have e := (abs_le.mp (v n b)).2
    rwa [if_neg z,sub_zero] at e
  have b := (abs_le.mp (v m (by omega))).1
  rw [if_pos (dvd_refl _)] at b
  have a : 0 < (m:ℝ)-d := sub_pos.mpr (by exact_mod_cast k)
  have g : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega))
  rw [threshold,div_le_iff₀ (by positivity)]
  linarith [contrast (by omega) j h,mul_le_mul_of_nonneg_left b a.le]

theorem one_fewer [NeZero d] : threshold (d+1) d = tolerance (d+1) := by
  simp [threshold,tolerance,pow_two]

end Budget
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
