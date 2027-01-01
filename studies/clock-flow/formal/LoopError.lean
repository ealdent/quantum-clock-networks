import ClockFlow.Dynamics

/-! A nearby inverse need not preserve any exact eigenvector. What
survives is a bound on the closure error for solutions that do exist. -/
noncomputable section
namespace ClockFlow
open Finset
variable {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c : ℂ} {x w e : P → E} {u v : E} {l : List P} {m : ℝ}
    {U : P → E ≃ₗᵢ[ℂ] E}

theorem run_dist (U : P → E ≃ₗᵢ[ℂ] E) (l : List P) (u v : E) :
    dist (run (fun i => ⇑(U i)) l u) (run (fun i => ⇑(U i)) l v) = dist u v := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih => rw [run,run,ih,(U i).isometry.dist_eq]

omit [InnerProductSpace ℂ E] in
theorem norm_with_distance (x y : E) : ‖x‖ ≤ ‖y‖ + dist y x := by
  simpa only [dist_zero_left] using dist_triangle (0 : E) y x

theorem contact_error (V : E ≃ₗᵢ[ℂ] E) {a w e : E}
    (gate : V (a-c • w) = a+c • w) (front : a+e-c • w = u) :
    dist (V u) (a+e+c • w) ≤ 2*‖e‖ ∧ ‖c‖*‖w‖ ≤ ‖u‖+‖e‖ := by
  have d : dist u (a-c • w) = ‖e‖ := by
    rw [← front,dist_eq_norm,show a+e-c • w-(a-c • w) = e by abel]
  have f : ‖a-c • w‖ ≤ ‖u‖+‖e‖ := by
    rw [← d]
    exact norm_with_distance _ _
  constructor
  · have h := dist_triangle (V u) (V (a-c • w)) (a+e+c • w)
    rw [(V.isometry.dist_eq),d,gate,dist_comm (a+c • w),
      dist_eq_norm (a+e+c • w),show a+e+c • w-(a+c • w) = e by abel] at h
    linarith
  have p := norm_sub_le (a+c • w) (a-c • w)
  rw [show a+c • w-(a-c • w) = (2*c) • w by module,norm_smul,norm_mul,
    Complex.norm_ofNat,← gate,V.norm_map] at p
  linarith

theorem chain_error (h : Links c (x+e) w l u v) (p : 0 ≤ m) (le : ∀ i, ‖e i‖ ≤ m)
    (gate : ∀ i, U i (x i - c • w i) = x i + c • w i) :
    dist (run (fun i => ⇑(U i)) l u) v ≤ 2*l.length*m ∧
    ∀ i ∈ l, ‖c‖ * ‖w i‖ ≤ ‖u‖ + 2*l.length*m := by
  induction l generalizing u with
  | nil =>
    change v = u at h
    simp [run,h]
  | cons i l ih =>
    rw [Links,Pi.add_apply] at h
    obtain ⟨d,q⟩ := contact_error (U i) (gate i) h.1
    obtain ⟨tail,rest⟩ := ih h.2
    simp only [run,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor
    · have t := dist_triangle (run (fun i => ⇑(U i)) l (U i u))
        (run (fun i => ⇑(U i)) l (x i+e i+c • w i)) v
      rw [run_dist] at t
      linarith [le i]
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · linarith [le j,mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) p]
    · have a := norm_with_distance (x i+e i+c • w i) (U i u)
      rw [(U i).norm_map] at a
      linarith [rest j hj,le i]

variable [Fintype P] {K D : Matrix P P ℂ} {o wo : E} {η : ℝ}

theorem correction (h : Balanced (K+D) o x wo w) : Balanced K o (x+act D w) wo w := by
  refine ⟨h.1,fun i => ?_⟩
  rw [Pi.add_apply,h.2]
  simp only [act,Matrix.add_apply,add_smul,sum_add_distrib]
  abel

theorem action_error (D : Matrix P P ℂ) {W : ℝ} (b : ∀ i, ‖w i‖ ≤ W)
    (pw : 0 ≤ W) (hd : ∀ i, ∑ j, ‖D i j‖ ≤ η) (i : P) : ‖act D w i‖ ≤ η*W := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (hd i) pw)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (b j) (norm_nonneg _)

theorem approximate_return [Nonempty P] (line : Line K c l)
    (h : Balanced (K+D) o x wo w) (nc : c ≠ 0)
    (gate : ∀ i, U i (x i - c • w i) = x i + c • w i)
    (ph : 0 ≤ η) (hd : ∀ i, ∑ j, ‖D i j‖ ≤ η)
    (small : 2*l.length*η < ‖c‖) :
    dist (run (fun i => ⇑(U i)) l (o+c • wo)) (o-c • wo) ≤
      (2*l.length*η) * ‖o+c • wo‖ / (‖c‖-2*l.length*η) := by
  obtain ⟨j,_,max⟩ := univ.exists_max_image (fun i => ‖w i‖) univ_nonempty
  have p := norm_nonneg (w j)
  have e := action_error D (fun i => max i (mem_univ _)) p hd
  have href := (line.ring nc _ _ _ _).mp (correction h)
  obtain ⟨a,b⟩ := chain_error href (mul_nonneg ph p) e gate
  rw [le_div_iff₀ (sub_pos.mpr small)]
  have lhs := mul_le_mul_of_nonneg_right a (sub_pos.mpr small).le
  have rhs := mul_le_mul_of_nonneg_left (b j (line.covers j))
    (show (0:ℝ) ≤ 2*l.length*η by positivity)
  linarith

end ClockFlow
