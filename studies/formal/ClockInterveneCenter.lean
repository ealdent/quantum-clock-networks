import Formal.ClockInterveneDependence

/-! Use the peak at command m and the m−1 neighboring values on either side. The dimension exclusion threshold decays polynomially even for an arbitrary joint event. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
open scoped Classical
open Bridge Harmonics
variable {m l : ℕ}
variable {A Z : Type} [Fintype A] [Fintype Z] [NeZero m]

def peak (m : ℕ) := 1/((m:ℝ)*m)
def tolerance (m : ℕ) := peak m / (1+((m-1:ℕ):ℝ)^2)

/-- This uses the case with both pulses at m and its neighbors. It
allows any joint effect on the handoff after the pulses. -/
theorem robust (H K : A → ℝ) (R : Z → ℝ) {r W : Table (A × Z)} (s : State r)
    (h : Invariant (sumLaw (fun x => H x + K x) R) r) (p : Positive W)
    (k : Fintype.card Z < m) {δ : ℝ}
    (fit : ∀ i : Fin (2*m), |Harmonics.chance H K (tick m) r W i.val -
      proposed m (i,i) (true,true)| ≤ δ) :
    tolerance m ≤ δ := by
  obtain ⟨I,b,c,a⟩ := expansion H K R (tick m) s h p
  have e := NeZero.pos m
  have d := (abs_le.mp (fit ⟨m,by omega⟩)).1
  rw [on_diagonal] at d
  change -δ ≤ Harmonics.chance H K (tick m) r W m -
    (if m ∣ m then 1/((m:ℝ)*m) else 0) at d
  rw [if_pos (dvd_refl m)] at d
  have l : ∀ n, 0 < n → n < 2*m → n ≠ m → Harmonics.chance H K (tick m) r W n ≤ δ := by
    intro n g j z
    have y := (abs_le.mp (fit ⟨n,j⟩)).2
    have u : ¬m ∣ n := by
      rintro ⟨w,rfl⟩
      rcases lt_trichotomy w 1 with q|q|q
      · rw [show w = 0 by omega,mul_zero] at g
        omega
      · simp [q] at z
      have b := Nat.mul_le_mul_left m (show 2 ≤ w by omega)
      omega
    rw [on_diagonal,if_neg u,sub_zero] at y
    exact y
  rw [tolerance,peak,div_le_iff₀ (by positivity)]
  linarith [centered_bound _ _ k a l]

theorem examples :
    tolerance 2 = 1/8 ∧ tolerance 3 = 1/45 ∧ tolerance 4 = 1/160 ∧
    tolerance 8 = 1/3200 := by norm_num [tolerance,peak]
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
