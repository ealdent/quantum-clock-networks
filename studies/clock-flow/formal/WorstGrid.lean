import ClockFlow.Spacing

/-! Allocate a hidden-channel pulse in each gap. Their lasting phases
add up to the worst possible global error, including the cap at pi. -/
noncomputable section
namespace ClockFlow.Transport
open Real Finset Pulse
variable {x t : ℝ}

theorem affordable (p : 0 ≤ x) (h : 0 ≤ t) (q : t ≤ bend x) :
    ∃ m w, 0 ≤ m ∧ m ≤ x ∧ w^2+m^2 = π^2 ∧ top w 1 = phase t := by
  have k : 0 ≤ π-t ∧ π^2-x^2 ≤ (π-t)^2 := by
    rw [bend,le_sub_comm,sqrt_le_iff] at q
    exact q
  let m := √(π^2-(π-t)^2)
  have j : m^2 = π^2-(π-t)^2 := sq_sqrt (by nlinarith [k.1])
  refine ⟨m,π-t,sqrt_nonneg _,?_,by linarith,by rw [stop,sub_sub_cancel]⟩
  exact sqrt_le_iff.mpr ⟨p,by linarith [k.2]⟩

theorem phase_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    (∏ i ∈ s, phase (w i)) = phase (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert a s h ih => rw [prod_insert h,sum_insert h,ih,Pulse.times]

variable {ι : Type*} {s : Finset ι} {f : ι → ℝ}

theorem worst_grid (q : ∀ i ∈ s, 0 ≤ f i) :
    ∃ m w : ι → ℝ, (∀ i ∈ s, 0 ≤ m i ∧ m i ≤ f i ∧
      w i ^ 2 + m i ^ 2 = π^2 ∧ hidden (m i) (w i) 1 = 0) ∧
      (∏ i ∈ s, top (w i) 1) = phase (cost s f) := by
  let A := ∑ i ∈ s, bend (f i)
  have e : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r*A = cost s f := by
    change ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r*A = min π A
    rcases le_total A π with j|j
    · exact ⟨1,zero_le_one,le_rfl,by rw [min_eq_right j,one_mul]⟩
    have k := pi_pos.trans_le j
    exact ⟨π/A,by positivity,(div_le_one k).mpr j,by rw [min_eq_left j,div_mul_cancel₀ _ k.ne']⟩
  obtain ⟨r,a,b,c⟩ := e
  have h (i : ι) : ∃ m w, 0 ≤ m ∧ m ≤ max (f i) 0 ∧ w^2+m^2 = π^2 ∧
      top w 1 = phase (r*bend (max (f i) 0)) :=
    affordable (le_max_right _ _) (mul_nonneg a (bend_nonneg _))
      (mul_le_of_le_one_left (bend_nonneg _) b)
  choose m w d using h
  refine ⟨m,w,fun i hi => ⟨(d i).1,by simpa [max_eq_left (q i hi)] using (d i).2.1,
    (d i).2.2.1,(joins _ _).2⟩,?_⟩
  rw [← c]
  unfold A
  rw [mul_sum,← phase_sum s (fun i => r*bend (f i))]
  apply prod_congr rfl
  exact fun i hi => by simpa [max_eq_left (q i hi)] using (d i).2.2.2

theorem reversal_threshold {M n : ℝ} (p : 1 ≤ n) :
    π ≤ n*bend (M/n) ↔ π^2*(2*n-1) ≤ M^2 := by
  have z : 0 < n := by linarith
  rw [← div_le_iff₀' z,bend,le_sub_comm,sqrt_le_iff]
  have h : 0 ≤ π-π/n := sub_nonneg.mpr (div_le_self pi_pos.le p)
  rw [and_iff_right h]
  field_simp
  constructor <;> intro e <;> linarith

end ClockFlow.Transport
