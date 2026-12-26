import Formal.ClockMismatch
import Formal.ClockLeakage
import Formal.ClockJointGap

/-!
Turn the arm and field estimates into approximation by a scalar
multiple of the normalized program state. The input need not have
unit norm. This allows a subsequent application to a projection.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token Program Readout

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (v : Program.Wave (graph n) B)

def pack {X Y : Type} (u : X → Y → ℂ) (z : X × Y) := u z.1 z.2

theorem packed (v : Program.Wave (graph n) B) :
    weight (pack v) = Program.norm v := by
  simp only [weight,pack,Fintype.sum_prod_type,Program.norm]

theorem near_ray {s : ℝ} (qs : 1 ≤ s) (bs : (baseRate n)⁻¹ ≤ s) :
    ∃ d : ℂ, weight (fun z => pack v z - d * pack (Program.ground F h) z) ≤
      branchFactor n s * Program.energy F h v := by
  let c := avg (component h v)
  let b := level (fixed (graph n))
  have nz : b ≠ 0 := by
    have z := count_pos (fixed (graph n))
    have a : 0 < Complex.normSq b := by unfold b; rw [level_sq]; positivity
    exact fun r => by rw [r,map_zero] at a; exact (lt_irrefl _ a)
  have a : family F h c = fun p x => c / b * Program.ground F h p x := by
    funext p x
    change family F h c p x = c / b * family F h b p x
    unfold family flat
    split
    · rw [← mul_assoc,div_mul_cancel₀ _ nz]
    simp
  refine ⟨c/b,?_⟩
  have r : weight (pack (fun p x => v p x - family F h c p x)) ≤
      branchFactor n s * Program.energy F h v := by
    rw [packed]
    exact to_family h v F qs bs
  rw [a] at r; exact r

open Intervention

theorem program_event (P : (ZMod n → Bool) → State (graph n) B → Prop)
    {s : ℝ} (qs : 1 ≤ s) (bs : (baseRate n)⁻¹ ≤ s)
    {r : ℝ} (lo : hit (Function.uncurry P) (pack v) ≤ r)
    (hi : hit (fun z => ¬P z.1 z.2) (pack v) ≤ 1 - r) :
    (Program.prob F h P - r)^2 ≤ 1 - Program.norm v +
      branchFactor n s * Program.energy F h v := by
  obtain ⟨d,k⟩ := near_ray F h v qs bs
  have h1 : weight (pack (Program.ground F h)) = 1 :=
    (packed _).trans (Program.normalized F h (track n)).1
  have a := (with_loss _ h1 lo hi d).trans (add_le_add le_rfl k)
  rw [packed] at a
  have b : hit (Function.uncurry P) (pack (Program.ground F h)) = Program.prob F h P := by
    simp only [hit, Fintype.sum_prod_type, Function.uncurry, pack, Program.prob]
  rw [b] at a
  exact a

end ClockNetwork.Circle
