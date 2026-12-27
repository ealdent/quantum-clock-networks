import Formal.RingSixScreen

/-!
Consequences of zero energy before a geometry is chosen. Equality of
the swap penalties forces every substituted ordinary weight to equal
the reference weight, including at dark outcomes.
-/
noncomputable section
namespace RingSix
open RingForest RingProduct RingObservation RingRows
open Finset

variable {E S I : Type} [Fintype E] [DecidableEq E] [Fintype S]
    {B : Basis E S I} {v : Local E I ℂ} {c : ℂ}

structure LevelRow (B : Basis E S I) (v : Local E I ℂ) (c : ℂ) : Prop where
  sum : ray v (plain B ∅) + ray v (plain B univ) = rootTwo*c
  phase : ∃ (U : Report E) (d : E), ∀ x, ordinary x → gauge U d x * ray v (plain B x) = c

def OneChange (B : Basis E S I) := ∀ v c, LevelRow B v c → c ≠ 0 →
  ray v (plain B ∅) = c ∨ ray v (plain B univ) = c

theorem raw_level [Nonempty E] [Nonempty S] {U : Report E} (p : energy (signal B v) U = 0) :
    ∃ c, LevelRow B v c := by
  let d := Classical.arbitrary E
  have nz : (↑(coeff S) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold coeff; positivity)
  let c := central (signal B v) / (↑(coeff S) : ℂ)
  have r (x) : signal B v x = (↑(coeff S) : ℂ) * ray v (plain B x) := rfl
  have e : central (signal B v) = (↑(coeff S) : ℂ)*c := (mul_div_cancel₀ _ nz).symm
  refine ⟨c,?_,U,d,?_⟩
  · apply mul_left_cancel₀ nz
    rw [mul_add,← r,← r,mul_left_comm _ rootTwo,← e,central,mul_div_cancel₀ _ rootTwo_ne]
  intro x a
  have m := calibrated_distance (signal B v) U d x
  rw [p,mul_zero] at m
  have z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm m (sq_nonneg _))))
  rw [adjusted,response,if_neg (not_or.mpr a),r,e,mul_left_comm] at z
  exact mul_left_cancel₀ nz z

theorem LevelRow.regular (p : LevelRow B v c) {x} (m : ordinary x) : ‖ray v (plain B x)‖ = ‖c‖ := by
  obtain ⟨U,d,h⟩ := p.phase
  exact (by simpa only [norm_mul,gauge_norm,one_mul] using congrArg norm (h _ m))

namespace Screen
variable (D : Screen B)

theorem vol (p : LevelRow B v c) (l : ℝ) : D.q (pureData v l) = ‖c‖^2 :=
  (watt_pure _ _ _).trans (congrArg (· ^ 2) (p.regular D.reg))

theorem square (p : LevelRow B v c) (l : ℝ) (x) (m : ordinary x) :
    let y := watt (D.swap (x,D.ref)) (pureData v l)
    let z := watt (D.swap (D.ref,x)) (pureData v l)
    (y+z)^2 = (y-z)^2 + (2*‖c‖^2)^2 := by
  have d := congrArg (fun a : ℂ => ‖a‖^2) (D.exchange v x D.ref)
  simp only [norm_mul,mul_pow,p.regular m,p.regular D.reg] at d
  dsimp only
  rw [watt_pure,watt_pure]
  linear_combination 4*d

theorem bill_nonneg (p : LevelRow B v c) (l : ℝ) (x) (m : ordinary x) :
    0 ≤ D.bill x (pureData v l) := by
  have z := D.square p l _ m
  simp only [bill,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    D.vol p,watt_pure] at z ⊢
  nlinarith [sq_nonneg (‖ray v (D.swap (x,D.ref))‖^2 - ‖ray v (D.swap (D.ref,x))‖^2)]

theorem scatter_nn (p : LevelRow B v c) (l : ℝ) : 0 ≤ D.scatter (pureData v l) := by
  rw [scatter,LinearMap.sum_apply]
  exact Finset.sum_nonneg fun i hi => D.bill_nonneg p _ _ (mem_filter.mp hi).2

theorem frozen {l : ℝ} (p : LevelRow B v c) (t : D.scatter (pureData v l) = 0)
    (x) (m : ordinary x) : watt (D.swap (x,D.ref)) (pureData v l) = D.q (pureData v l) := by
  rw [scatter,LinearMap.sum_apply] at t
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
    D.bill_nonneg p _ i (mem_filter.mp hi).2)).mp t x (mem_filter.mpr ⟨mem_univ _,m⟩)
  simp only [bill,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,D.vol p] at z ⊢
  have w := D.square p l x m
  dsimp only at w
  rw [sub_eq_zero.mp z,right_eq_add] at w
  linarith only [sq_eq_zero_iff.mp w,z]

theorem alternative (one : OneChange B) (p : LevelRow B v c) (l : ℝ) :
    (D.q (pureData v l) = 0 ∧ watt (plain B ∅) (pureData v l) = watt (plain B univ) (pureData v l))
    ∨ D.gain (pureData v l) ≤ 0 := by
  by_cases z : c = 0
  · left
    have w := p.sum
    rw [z,mul_zero] at w
    simp [D.vol p,z,watt_pure,eq_neg_of_add_eq_zero_left w]
  right
  have d := regular_mass p.sum (one _ _ p z)
  simp only [gain,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    D.vol p,watt_pure,d]
  linarith only [mul_le_mul_of_nonneg_right regular_strict.le (sq_nonneg ‖c‖)]

theorem corners_le (one : OneChange B) (p : LevelRow B v c) (l : ℝ) :
    D.gain (pureData v l) ≤ watt (plain B ∅) (pureData v l) ∧
    D.gain (pureData v l) ≤ watt (plain B univ) (pureData v l) := by
  rcases D.alternative one p l with ⟨h,k⟩|h
  · simp only [gain,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h,k]
    constructor <;> linarith
  rw [watt_pure,watt_pure]
  exact ⟨h.trans (sq_nonneg _),h.trans (sq_nonneg _)⟩

end Screen
end RingSix
