import ClockFlow.Attenuation

/-! One-sided probability test for commutation of heat kernels.
The upper bound is uniform even when the kernels have no bounded inverse. -/
noncomputable section
namespace ClockFlow.Balance
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B J L K : E →L[ℝ] E} {x : E} {t δ : ℝ}

theorem mixed (e : Energy B L K) (x y : E) :
    first L (x+y)-first L (x-y) = 4*inner ℝ y (L x+K x) := by
  simp only [first,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  rw [e.adj x y,real_inner_comm y (K x)]
  ring

theorem operator (e : Energy B L K) {r : ℝ}
    (m : ∀ x, |first L x| ≤ r * ‖x‖^2) (x : E) : ‖L x + K x‖ ≤ r*‖x‖ := by
  by_cases z : x = 0
  · simp [z]
  have n := norm_pos_iff.mpr z
  let v := L x + K x
  by_cases u : v = 0
  · change ‖v‖ ≤ _
    rw [u,norm_zero]
    have k := (abs_nonneg _).trans (m x)
    exact mul_nonneg (nonneg_of_mul_nonneg_left k (sq_pos_of_pos n)) n.le
  have b := norm_pos_iff.mpr u
  let y := (‖x‖/‖v‖) • v
  have q : ‖y‖ = ‖x‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos n b),
      div_mul_cancel₀ _ b.ne']
  have w := (sub_le_sub (abs_le.mp (m (x+y))).2 (abs_le.mp (m (x-y))).1)
  have j : inner ℝ y (L x+K x) = ‖x‖*‖v‖ := by
    change inner ℝ ((‖x‖/‖v‖) • v) v = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  rw [mixed e,j,norm_add_sq_real,norm_sub_sq_real,q] at w
  change ‖v‖ ≤ _
  apply le_of_mul_le_mul_left _ n
  linarith

def Test (A B : E →L[ℝ] E) (δ : ℝ) :=
  ∀ x, ‖B (A x)‖^2 ≤ ‖A (B x)‖^2 + δ*‖x‖^2

theorem commutator [CompleteSpace E] (d : Kernels A B J) (p : Test A B δ) (x : E) (h : 0 < t) :
    ‖A (B x)-B (A x)‖ ≤ price δ t*‖x‖ := by
  have g : Dominates (turn A B J) (-turn B A J) δ := by
    intro y
    change ‖-J (B (A y))‖^2 ≤ ‖J (A (B y))‖^2 + _
    rw [norm_neg,d.norm,d.norm]
    exact p y
  have k := operator d.generator (fun y => numerical d.generator g y h) x
  change ‖J (A (B x))+ -J (B (A x))‖ ≤ _ at k
  rwa [← sub_eq_add_neg,← map_sub,d.norm] at k

theorem small (h : 0 < t) : price 0 (t^2) ≤ 4/t := by
  have a : 0 < 1+t := by positivity
  have u := log_le_log (by positivity : 0 < 1+t^2) (by nlinarith : 1+t^2 ≤ (1+t)^2)
  rw [log_pow] at u
  norm_num at u
  rw [price,div_le_iff₀ (by positivity),sq,← mul_assoc,div_mul_cancel₀ _ h.ne']
  rw [sq] at u
  linarith [log_le_sub_one_of_pos a]

theorem exact [CompleteSpace E] (d : Kernels A B J) :
    Test A B 0 ↔ ∀ x, A (B x)=B (A x) := by
  constructor
  · intro p x
    by_contra q
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr q)
    obtain ⟨t,c⟩ := exists_gt (4*‖x‖/‖A (B x)-B (A x)‖)
    have f := (show 0 ≤ 4*‖x‖/‖A (B x)-B (A x)‖ by positivity).trans_lt c
    have g := (commutator d p x (sq_pos_of_pos f)).trans
      (mul_le_mul_of_nonneg_right (small f) (norm_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ f] at g
    rw [div_lt_iff₀ h] at c
    linarith
  intro p x
  rw [p,zero_mul,add_zero]

end ClockFlow.Balance
