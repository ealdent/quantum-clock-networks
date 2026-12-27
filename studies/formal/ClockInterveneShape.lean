import Formal.ClockInterveneOnePair
import Formal.ClockInterveneCoset

/-! For a fixed outside spectrum, 2d possible commands per person suffice to decide exact simulation, where d counts outside basis states. The witness needs only the coincidence event. The converse fits the complete data. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
open scoped Classical
open Bridge Harmonics
variable {m l : ℕ}
variable [NeZero m] {Z : Type} [Fintype Z] (R : Z → ℝ)

theorem realize (a : contains R (tick m) m) (l : ℕ) : reproduces R m l :=
  enough_levels P Q R F (response m) (show State (target m) from pair_valid)
    (show State (target m) from pair_valid) fixed lattice a

/-- All energies of the uncontrolled register are specified in advance.
The controlled link and the fixed meter channel may be freely chosen. -/
theorem classification (a : 0 < l) (b : 2*Fintype.card Z ≤ l) :
    reproduces R m l ↔ contains R (tick m) m :=
  ⟨fun h => structure_needed R h a b,fun h => realize R h l⟩

theorem all_lengths :
    (∀ l : ℕ, reproduces R m l) ↔ contains R (tick m) m := by
  exact ⟨fun h => (classification R (l := 2*Fintype.card Z+1)
    (by omega) (by omega)).mp (h _),fun h => realize R h⟩

/-- A finite alternative with fewer than m basis states must leave a
detectable residue. The bounds below count unconditional events. -/
theorem error_floor {A : Type} [Fintype A] (H K : A → ℝ)
    {r W : Table (A × Z)} (s : State r)
    (h : Invariant (sumLaw (fun x => H x + K x) R) r) (p : Positive W)
    (k : Fintype.card Z < m) {δ : ℝ}
    (fit : ∀ i : Fin m, |Harmonics.chance H K (tick m) r W i.val -
       proposed m (i,i) (true,true)| ≤ δ) :
    1/((m:ℝ)*m) ≤ (1 + ((2:ℝ)^(m-1)-1)^2 * ((m-1 : ℕ):ℝ))*δ := by
  have b := quiet H K R (tick m) s h p (l := m-1) (by omega)
  have a := (abs_le.mp (fit 0)).1
  rw [on_diagonal,Fin.val_zero,if_pos (dvd_zero _)] at a
  have e : (∑ i ∈ range (m-1), Harmonics.chance H K (tick m) r W (i+1)) ≤
      ((m-1:ℕ):ℝ) * δ := by
    calc
      _ ≤ ∑ _ ∈ range (m-1), δ := by
        refine sum_le_sum fun i u => ?_
        have v := mem_range.mp u
        have z := (abs_le.mp (fit ⟨i+1,by omega⟩)).2
        rw [same_witness (by omega) (by omega),sub_zero] at z
        exact z
      _ = _ := by simp
  linarith [mul_le_mul_of_nonneg_left e (sq_nonneg ((2:ℝ)^(m-1)-1))]
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
