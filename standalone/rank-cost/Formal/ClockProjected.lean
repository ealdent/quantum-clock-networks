import Formal.ClockBlank

/-!
Every zero-energy amplitude in the larger problem already belongs to
the image of the product isometry. Spatial trials lie in it too.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0)

def Allowed (z : Basis n q) := ∃ i, Wall.walls z.1 = {i} ∧ Sound i z.2

omit [NeZero q] in
theorem legal_iff (z : Basis n q) (p : ZMod n → Bool) :
    Wall.Legal (run (parity (graph n)) p) z ↔ Allowed z ∧ Match z.2 p := by
  simp only [Wall.Legal,valid_iff,Allowed,← and_assoc,exists_and_right]

def sheet (w : Wall.Index n q → ℂ) (z : Basis n q) : ℂ :=
  if Allowed z then factor h z.2 * w (Wall.index z.1) else 0

variable (w : Wall.Index n q → ℂ)

include e

omit [NeZero q] in
theorem image :
    encode h q (sheet h w) = Wall.history (parity (graph n)) h w := by
  funext p z
  rw [Wall.branch_mode _ _ e]
  change init (aux h z.2) p * sheet h w z = _
  rw [Wall.mode,legal_iff,sheet]
  by_cases k : Match z.2 p
  · by_cases a : Allowed z
    · rw [if_pos a,if_pos ⟨a,k⟩,← mul_assoc,multiply h k]
    simp [a]
  simp [k,incompatible h k]

theorem sheet_weight : weight (sheet h w) = Circle.multiplicity n * weight w := by
  rw [← isometry h,image h e,Wall.history_mass _ h e]

theorem sheet_energy : cost h (sheet h w) = Wall.kinetic w := by
  rw [cost,image h e,Wall.history_energy _ h e]

omit e in
def zeros (q : ℕ) [NeZero q] : Wall.Labels n q →ₗ[ℂ] Psi n q where
  toFun g := sheet h (Wall.repeatAt g)
  map_add' g r := by
    funext z
    simp only [sheet,Wall.repeatAt,Pi.add_apply]
    split_ifs <;> ring
  map_smul' c g := by
    funext z
    simp only [sheet,Wall.repeatAt,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

theorem ground_iff (u : Psi n q) :
    cost h u = 0 ↔ u ∈ LinearMap.range (zeros h q) := by
  rw [cost,Wall.all_ground _ _ e]
  have r (g : Wall.Labels n q) :
      Wall.zeroMap (parity (graph n)) h q g = encode h q (zeros h q g) :=
    (image h e _).symm
  simp only [LinearMap.mem_range,r,(faithful h (q:=q)).eq_iff]

open scoped Wall in
theorem dimension :
    Module.finrank ℂ (LinearMap.range (zeros h q)) = n.gcd q := by
  have r : Function.Injective (zeros h q) := by
    intro g f k
    apply Wall.zeroMap_injective (parity (graph n)) h e
    exact ((image h e (Wall.repeatAt g)).symm.trans
      (congrArg (encode h q) k)).trans (image h e _)
  rw [LinearMap.finrank_range_of_inj r,Module.finrank_pi,ZMod.card]

end ClockNetwork.Fresh
