import ClockFlow.Angles

/-! Each site consumes an angle strictly between 0 and π, even for
negative local offsets. Merging two successive sites adds their angles. -/
noncomputable section
namespace ClockFlow.Scale
open Real
variable {s t x : ℝ}

def turn (t : ℝ) := π/2 - arctan t

def merge (s t : ℝ) := (s*t-1)/(s+t)

def budget (l : List ℝ) := (l.map turn).sum

theorem turn_pos (t : ℝ) : 0 < turn t := sub_pos.mpr (arctan_lt_pi_div_two t)

theorem turn_lt (t : ℝ) : turn t < π := by
  unfold turn
  linarith [(arctan_mem_Ioo t).1]

theorem turn_anti : StrictAnti turn :=
  fun _ _ h => sub_lt_sub_left (arctan_strictMono h) _

theorem turn_neg (t : ℝ) : turn (-t) = π - turn t := by
  rw [turn,turn,arctan_neg]
  ring

theorem pair_turn : turn s + turn t < π ↔ 0 < s+t := by
  rw [add_comm (turn s),← lt_sub_iff_add_lt,← turn_neg,turn_anti.lt_iff_gt]
  constructor <;> intro h <;> linarith

theorem pair_boundary : turn s + turn t = π ↔ s+t = 0 := by
  rw [add_comm (turn s),← eq_sub_iff_add_eq,← turn_neg,turn_anti.injective.eq_iff]
  constructor <;> intro e <;> linarith

theorem cot_turn (t : ℝ) : cos (turn t) = t * sin (turn t) := by
  rw [turn,cos_pi_div_two_sub,sin_pi_div_two_sub,sin_arctan,cos_arctan]
  ring

theorem from_cot (p : 0 < x) (h : x < π) (e : cos x = t * sin x) : turn t = x := by
  have a : tan (π/2-x) = t := by
    rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,e,
      mul_div_cancel_right₀ _ (sin_pos_of_pos_of_lt_pi p h).ne']
  rw [turn,← a,arctan_tan (by linarith) (by linarith)]
  ring

theorem merge_angle (h : 0 < s+t) : turn (merge s t) = turn s + turn t := by
  apply from_cot (add_pos (turn_pos _) (turn_pos _)) (pair_turn.mpr h)
  rw [cos_add,sin_add,cot_turn,cot_turn,merge]
  field_simp
  ring

@[simp] theorem budget_cons (t : ℝ) (l : List ℝ) : budget (t::l) = turn t + budget l := by
  simp [budget]

theorem budget_nonneg (l : List ℝ) : 0 ≤ budget l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih => rw [budget_cons]; exact add_nonneg (turn_pos _).le ih

theorem budget_pos {l : List ℝ} (ne : l ≠ []) : 0 < budget l := by
  cases l with
  | nil => contradiction
  | cons t l => rw [budget_cons]; exact add_pos_of_pos_of_nonneg (turn_pos _) (budget_nonneg _)

theorem merge_budget (l : List ℝ) (h : 0 < s+t) :
    budget (merge s t :: l) = budget (s :: t :: l) := by
  simp only [budget_cons,merge_angle h,add_assoc]

end ClockFlow.Scale
