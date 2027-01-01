import ModularTime.AreaFollowAction

/-! One finite-mode lower bound used both at the number endpoint and
on bands with positive frequency weights. For a C¹ representative the
only derivative hypothesis on each local transition is one-sided. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Finset Set
open scoped InnerProductSpace
set_option maxHeartbeats 1450000
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Finset ι} {c n : ι → ℝ} {C a b : ℝ}

theorem band_slope {D : ι → H →L[ℝ] H} {x : H}
    (hc : ∀ j ∈ s, 0 ≤ c j) (hp : 0 ≤ C) (hn : ∀ j ∈ s, 0 ≤ n j)
    (h : ∀ j ∈ s, c j*‖x‖^2-C*‖x‖*√(n j) ≤ -⟪x,D j x⟫_ℝ) :
    (∑ j ∈ s, c j^2)*‖x‖^2-C*√(∑ j ∈ s, c j^2)*(‖x‖*√(∑ j ∈ s, n j)) ≤
       -⟪x,mix s c D x⟫_ℝ := by
  have hs := sum_mul_sq_le_sq_mul_sq s c (fun j => √(n j))
  rw [sum_congr (s₁:=s) (g:=n) rfl (fun j hj => Real.sq_sqrt (hn j hj))] at hs
  have ht : ∑ j ∈ s, c j*√(n j) ≤ √(∑ j ∈ s, c j^2)*√(∑ j ∈ s, n j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (sum_nonneg hn)]
    exact hs
  have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*‖x‖)
  apply le_trans (b:=(∑ j ∈ s, c j^2)*‖x‖^2-C*‖x‖*(∑ j ∈ s, c j*√(n j)))
  · linarith only [hm]
  rw [mix_apply,inner_sum,← sum_neg_distrib,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left (h j hj) (hc j hj)]

def bandRoot (s : Finset ι) (n : ℝ → ι → ℝ) (u : ℝ) := √(∑ j ∈ s, n u j)

theorem band_action {q v : ℝ → H} {n : ℝ → ι → ℝ} {A B D : ℝ → ι → H →L[ℝ] H}
    (hab : a ≤ b) (hc : ∀ j ∈ s, 0 ≤ c j) (hs : 0 < ∑ j ∈ s, c j^2)
    (hp : 0 ≤ C) (hd : ∀ u, HasDerivAt q (v u) u)
    (hv : Continuous v) (h0 : q a = 0) (h1 : q b = 0) (hm : action a b q = 1)
    (ht : ∀ u, Transitions s (A u) (B u))
    (hl : ∀ j ∈ s, ∀ u, HasDerivAt (fun t => A t j) (D u j) u)
    (hb : ∀ j ∈ s, Continuous fun t => B t j)
    (hf : ∀ j ∈ s, Continuous fun t => D t j)
    (he : Continuous (bandRoot s n))
    (hn : ∀ u ∈ Icc a b, ∀ j ∈ s, ‖A u j (q u)‖^2 ≤ n u j)
    (hr : ∀ u ∈ Icc a b, ∀ j ∈ s,
      c j*‖q u‖^2-C*‖q u‖*√(n u j) ≤ -⟪q u,D u j (q u)⟫_ℝ) :
    √(∑ j ∈ s, c j^2) ≤
    √(action a b v)*(√(action a b (bandRoot s n))+√(1+action a b (bandRoot s n)))+
       C*√(action a b (bandRoot s n)) := by
  have hn' (u) (hu : u ∈ Icc a b) (j) (hj : j ∈ s) : 0 ≤ n u j :=
    (sq_nonneg _).trans (hn u hu j hj)
  refine path_estimate (A:=fun u => mix s c (A u)) (B:=fun u => mix s c (B u))
    (D:=fun u => mix s c (D u)) hab hs hp hd ?_ (fun u => (ht u).adjoint c) hv
    ?_ ?_ he h0 h1 hm ?_ (fun u _ => (ht u).raise _ _) ?_
  · intro u
    exact HasDerivAt.fun_sum (A:=fun j t => c j • A t j)
      (fun j hj => (hl j hj u).const_smul (c j))
  · exact continuous_finset_sum (f:=fun j t => c j • B t j) s
      (fun j hj => (hb j hj).const_smul (c j))
  · exact continuous_finset_sum (f:=fun j t => c j • D t j) s
      (fun j hj => (hf j hj).const_smul (c j))
  · intro u hu
    rw [bandRoot,Real.sq_sqrt (sum_nonneg (hn' u hu))]
    exact lower_norm hc _ (hn u hu)
  intro u hu
  exact band_slope hc hp (hn' u hu) (hr u hu)

end ModularTime.Gowdy.Follow
