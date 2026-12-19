import Formal.ClockWitnessPrecision

/-!
The exact optimization on the actual clock Hamiltonians.
The interval for a 99 percent agreement requirement has
width one hundred-millionth. No floating point is involved.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (p : δ ≠ 0)
include s p

theorem interval_bound {b a g : ℝ} (j : Best P d b g) (z : 0 ≤ a)
    (k : b ≤ accuracy d a) : optimum d a ≤ g ∧ g ≤ factor d a * (1+a*(1-b)) := by
  obtain ⟨u,n,e,w,r⟩ := three_banks P d z
  have x := j.2 (copies G (Slots d)) (copies_sym _ s) (third P d)
    (fun _ : Unit => u) (fun _ => Register.total d δ + level δ (center d))
    (fun _ => e) (by simp [n]) (by simp [w,k])
  obtain ⟨y,ny,ey,bh,yg⟩ := j.1
  constructor
  · simpa [r] using x
  have a' := three_bound _ _ _ _ _ (bank_ladder P d) (pair_sym _ (copies_sym _ s))
    (copies_sym _ s) p ey (third P d) z
  rw [ny,yg] at a'
  exact a'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl bh) z)) (factor_pos z).le)

theorem ninety_nine :
    ∃ g, Best P 6 (99/100) g ∧ 30946712/100000000 ≤ g ∧ g ≤ 30946713/100000000 := by
  obtain ⟨g,h⟩ := best_exists P s p (d:=6) (99/100) (by norm_num)
  obtain ⟨a,b,c⟩ := six_value
  obtain ⟨u,v⟩ := interval_bound P s p h near_pos a
  exact ⟨g,h,b.trans u,v.trans c⟩

section
local instance : Fact (2 < (6:ℕ)) := ⟨by decide⟩
set_option synthInstance.maxSize 1024

omit s p in
theorem six_certificates :
    Best sixBanks 6 0 (3/4) ∧ Best sixBanks 6 1 (1/6) ∧
    ∃ g, Best sixBanks 6 (99/100) g ∧ 30946712/100000000 ≤ g ∧ g ≤ 30946713/100000000 := by
  have b := plateau sixBanks ring_sym spacing_pos.ne' (by rw [six_agreement];norm_num : (0:ℝ) ≤ accuracy 6 0)
  rw [even_ticks (by decide : Even 6)] at b
  exact ⟨b,by simpa using exact_end sixBanks ring_sym spacing_pos.ne' (d:=6),
    ninety_nine sixBanks ring_sym spacing_pos.ne'⟩
end

end ClockNetwork.Witness
