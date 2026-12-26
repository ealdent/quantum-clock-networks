import Formal.ClockCoins

/-!
Erase the local program register. This is a product isometry for every
raw word, with one blank direction. Pull back the physical energy through
it. No program field term survives, even on states of high energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

abbrev Basis (n q : ℕ) [NeZero n] [Fact (2 < n)] := Wall.Space n q Bool
abbrev Psi (n q : ℕ) [NeZero n] [Fact (2 < n)] := Basis n q → ℂ

variable (h : Program.Field (ZMod n))

def encode (q : ℕ) : Psi n q →ₗ[ℂ] Wall.Wave n q Bool where
  toFun u p z := init (aux h z.2) p * u z
  map_add' _ _ := by funext p z; exact mul_add ..
  map_smul' _ _ := by funext p z; exact mul_left_comm ..

variable (u : Psi n q)

omit [NeZero q] in
theorem row (z : Basis n q) :
    ∑ p, Complex.normSq (encode h q u p z) = Complex.normSq (u z) := by
  change ∑ p, Complex.normSq (init (aux h z.2) p * u z) = _
  simp only [map_mul,← sum_mul]
  change weight (init _) * _ = _
  rw [init_unit,one_mul]

theorem by_rows {B : Type} [Fintype B]
    (f : Wall.Wave n q B) (g : Wall.Space n q B → ℂ)
    (k : ∀ z, ∑ p, Complex.normSq (f p z) = Complex.normSq (g z)) :
    ∀ inst : Fintype (Wall.Space n q B), Wall.mass f = @weight _ inst g := by
  let defaultBasis : Fintype (Wall.Space n q B) := inferInstance
  intro inst
  rw [Subsingleton.elim inst defaultBasis,Wall.mass]
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl fun z _ => k z

theorem isometry : Wall.mass (encode h q u) = weight u :=
  by_rows (encode h q u) u (row h u) _

theorem faithful : Function.Injective (encode h q) := by
  intro v w k
  have a := isometry h (v-w)
  rw [map_sub,k,sub_self] at a
  have b : Wall.mass (0 : Wall.Wave n q Bool) = 0 := by simp [Wall.mass,weight]
  rw [b,weight,eq_comm,sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at a
  funext z
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (a z (mem_univ _)))

def cost := Wall.joint (parity (graph n)) h (encode h q u)

theorem no_field : Wall.field h (encode h q u) = 0 := by
  apply (Wall.all_inputs ..).mpr
  intro p i b z
  by_cases d : z.2 i = none
  · have k := init_compatible (aux h z.2) p i b
    have e (a) : (aux h z.2).amp i a = h.amp i a := if_pos d
    rw [e,e] at k
    rw [Wall.checkInput,if_pos d]
    change _ * (init _ _ * u z) - _ * (init _ _ * u z) = 0
    rw [← mul_assoc,k,mul_assoc,sub_self]
  simp [Wall.checkInput,d]

theorem cost_nonneg (e : (n:ZMod q) ≠ 0) : 0 ≤ cost h u :=
  Wall.joint_nn _ h e _

end ClockNetwork.Fresh
