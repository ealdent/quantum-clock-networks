import ModularTime.TailBounds
import ModularTime.Threshold

/-! Two elementary estimates on finite weighted Gaussian tails.
A decreasing potential replaces integration of a cumulative weight bound. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
noncomputable section
variable {I : Type}

theorem radial_tail (s : Finset I) (x w : I → ℝ) (pw : ∀ i, 0 ≤ w i)
    {r d h : ℝ} (a : cutoff ≤ r) (out : ∀ i ∈ s, r ≤ x i)
    (bound : ∀ b, r ≤ b → h + ∑ i ∈ s with x i ≤ b, w i ≤ 2+allow d b) :
    ∑ i ∈ s, w i * G (x i) ≤ (2-h)*G r + 8/5*(allow d r*G r) := by
  classical
  induction s using Finset.strongInductionOn generalizing r h with
  | _ s ih =>
    have small : h ≤ 2+allow d r := le_trans (le_add_of_nonneg_right
      (sum_nonneg (s := s.filter (fun i => x i ≤ r)) fun i _ => pw i)) (bound _ le_rfl)
    rcases s.eq_empty_or_nonempty with e|ne
    · rw [e,sum_empty]
      linarith only [mul_le_mul_of_nonneg_right small (positive r).le,
        mul_nonneg (allow_nonneg d r) (positive r).le]
    obtain ⟨j,hj,hx⟩ := s.exists_min_image x ne
    have y := out j hj
    have q : ∀ b, x j ≤ b →
        h+w j + (∑ i ∈ s.erase j with x i ≤ b, w i) ≤ 2+allow d b := by
      intro b hb
      have u := bound b (y.trans hb)
      rw [← add_sum_erase _ _ (mem_filter.mpr ⟨hj,hb⟩ : j ∈ s.filter (fun i => x i ≤ b)),
        ← filter_erase,← add_assoc] at u
      exact u
    have k := ih _ (erase_ssubset hj) (a.trans y)
      (fun i hi => hx i (mem_of_mem_erase hi)) q
    have m := down (by linarith [cutoff_pos] : 0 ≤ r) y
    rw [← add_sum_erase _ _ hj]
    linarith only [k,move (r := r) (s := x j) d,
      mul_le_mul_of_nonneg_right small (sub_nonneg.mpr m)]

def Near (x w : I → ℝ) (d : ℝ) [Fintype I] : Prop :=
  ∀ r, cutoff ≤ r → ∑ i with |x i| ≤ r, w i ≤ 2+68*d^2*r^3

theorem truncated [Fintype I] {x w : I → ℝ} (pw : ∀ i, 0 ≤ w i)
    {d : ℝ} (bound : Near x w d) :
    ∑ i, w i * G (max cutoff |x i|) ≤ 2*G cutoff + 5*d^2 := by
  have k := radial_tail univ (fun i => max cutoff |x i|) w pw (h := 0)
    (d := d) le_rfl (fun i _ => le_max_left _ _) (by
      intro b hb
      simpa [max_le_iff,hb] using (bound b hb).trans (add_le_add le_rfl (cubic d hb)))
  have m : 8/5*(allow d cutoff*G cutoff) ≤ 5*d^2 := by
    simp only [allow,sub_self,mul_zero,exp_zero,mul_one]
    have n := mul_le_mul_of_nonneg_left at_cutoff (sq_nonneg d)
    unfold cutoff at *
    linarith only [n,sq_nonneg d]
  linarith only [k,m]

theorem outer_side {g : ℝ} (p : 1 ≤ g) (s : Finset I) (x w : I → ℝ)
    (pack : Packed x w g) (pw : ∀ i, 0 ≤ w i)
    {r : ℝ} (hr : 4/3 ≤ r) (out : ∀ i ∈ s, r ≤ x i) :
    ∑ i ∈ s, w i * G (x i) ≤ 201/200*G r := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      have u := positive r
      positivity
    obtain ⟨j,hj,lo⟩ := s.exists_min_image x h
    let f := fun i => x i < x j+1
    have sub : s.filter (fun i => ¬ f i) ⊂ s :=
      ⟨filter_subset _ _,fun e => (mem_filter.mp (e hj)).2 (by unfold f;linarith)⟩
    have b := ih _ sub (by linarith : 4/3 ≤ r+1) (by
      intro i hi
      have u := le_of_not_gt (mem_filter.mp hi).2
      linarith only [u,out j hj])
    have cap := pack (s.filter f) (by
      intro i hi k hk
      obtain ⟨u,v⟩ := mem_filter.mp hi
      obtain ⟨y,z⟩ := mem_filter.mp hk
      unfold f at v z
      rw [abs_lt]
      constructor <;> linarith [lo i u,lo k y])
    have a : ∑ i ∈ s.filter f, w i * G (x i) ≤ G r := by
      apply le_trans _ (mul_le_of_le_one_left (positive r).le cap)
      rw [partMass,sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (down (by linarith) (out i (mem_filter.mp hi).1)) (pw i)
    rw [← sum_filter_add_sum_filter_not s f]
    linarith only [a,b,fall hr]

theorem outer {g : ℝ} (p : 1 ≤ g) (s : Finset I) (x w : I → ℝ)
    (pack : Packed x w g) (pw : ∀ i, 0 ≤ w i)
    {r : ℝ} (hr : 4/3 ≤ r) (out : ∀ i ∈ s, r ≤ |x i|) :
    ∑ i ∈ s, w i * G (x i) ≤ 201/100*G r := by
  let f := fun i => 0 ≤ x i
  have a := outer_side p (s.filter f) x w pack pw hr
    (fun i hi => (out i (mem_filter.mp hi).1).trans_eq (abs_of_nonneg (mem_filter.mp hi).2))
  have b := outer_side p (s.filter fun i => ¬f i) (fun i => -x i) w (by
    intro t h
    refine pack t fun i hi j hj => ?_
    simpa only [neg_sub_neg,abs_sub_comm] using h j hj i hi) pw hr
    (fun i hi => (out i (mem_filter.mp hi).1).trans_eq
      (abs_of_nonpos (le_of_not_ge (mem_filter.mp hi).2)))
  simp only [show ∀ u, G (-u) = G u by simp [G]] at b
  rw [← sum_filter_add_sum_filter_not s f]
  linarith only [a,b]
end
end ModularTime.Mixed
