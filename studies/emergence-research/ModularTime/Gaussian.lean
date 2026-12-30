import ModularTime.Tail

/-! Weighted Gaussian bound for a family of marks with a short-window
packing bound and a quadratic excess bound at a nearly minimal gap. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
noncomputable section
variable {I : Type} [Fintype I] {k d B : ℝ} {x w : I → ℝ}

def Majorant (k B : ℝ) : Prop :=
  ∀ u v, u + v = 1 → kernel k u + kernel k v ≤ B

def gain (k d B : ℝ) := B - penalty d * kernel (k-2) 1

theorem reflect (u k : ℝ) : kernel k |u| = kernel k u := by simp [kernel]
theorem unit_value (k : ℝ) : kernel k 0 = 1 := by simp [kernel]
theorem gpos (k x : ℝ) : 0 < kernel k x := exp_pos _
theorem lower_base (a : 0 ≤ d) (b : d ≤ 1/3) (h : Majorant k B) :
    1 + G cutoff * kernel (k-2) 1 ≤ gain k d B := by
  have u := h 0 1 (by norm_num)
  rw [unit_value,tilt] at u
  have v : 1/8 ≤ G 1 := by
    rw [G,one_pow,neg_mul,mul_one,exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le (exp_pos (2:ℝ)) exp_high.le
  have m : G cutoff + penalty d ≤ G 1 := by linarith only [at_cutoff,v,(small a b).2.2]
  unfold gain
  linarith only [u,mul_le_mul_of_nonneg_right m (gpos (k-2) 1).le]

theorem pair_bound (hk : 2 ≤ k) (lo : 0 ≤ d) (h : Majorant k B)
    (x y : ℝ) (hxy : 1+d ≤ |x|+|y|) : kernel k x + kernel k y ≤ gain k d B := by
  have aux (r s : ℝ) (rs : |r| ≤ |s|) (gap : 1+d ≤ |r|+|s|) :
      kernel k r + kernel k s ≤ gain k d B := by
    have a : abs (|r|) ≤ abs (-|s|) := by simpa using rs
    have g : 1+d ≤ abs (|r| - -|s|) := gap.trans (by rw [sub_neg_eq_add];exact le_abs_self _)
    obtain ⟨u,v,m,n⟩ := compress hk a (by linarith)
    have e := (n d lo g).trans (h u v m)
    rw [reflect,show kernel k (-|s|) = kernel k s by simp [kernel]] at e
    exact le_sub_iff_add_le.mpr e
  rcases le_total |x| |y| with a|a
  · exact aux x y a hxy
  · rw [add_comm]
    exact aux y x a (by linarith)

theorem slice (hk : 2 ≤ k) (lo : 0 ≤ d) (hi : d ≤ 1/3) (h : Majorant k B)
    (pack : Packed x w (1+d)) (p : ∀ i, 0 ≤ w i) (q : I → ℝ) (t : ℝ)
    (le : t ≤ G cutoff * kernel (k-2) 1) (cap : ∑ i with 0 < q i, w i ≤ 2)
    (nonneg : ∀ i, 0 ≤ q i) (point : ∀ i, 0 < q i → q i + t ≤ kernel k (x i)) :
    ∑ i, w i*q i ≤ gain k d B - 2*t := by
  have b := lower_base lo hi h
  have upper : G cutoff * kernel (k-2) 1 ≤ 1 := by
    have v : kernel (k-2) 1 ≤ 1 := (decay (sub_nonneg.mpr hk) (a := 0)
      le_rfl (abs_nonneg 1)).trans (unit_value _).le
    exact (mul_le_of_le_one_right (positive _).le v).trans (by linarith only [at_cutoff])
  have u (i) : q i ≤ gain k d B - 2*t := by
    rcases (nonneg i).eq_or_lt with e|e
    · linarith
    have g : kernel k (x i) ≤ 1 :=
      (decay (by linarith : 0 ≤ k) le_rfl (abs_nonneg _)).trans (unit_value _).le
    linarith only [g,b,le,point i e]
  refine limited pack p q (by linarith) cap nonneg u ?_
  intro i j gap
  rcases (nonneg i).eq_or_lt with e|e
  · linarith [u j]
  rcases (nonneg j).eq_or_lt with a|a
  · linarith [u i]
  linarith only [pair_bound hk lo h _ _ gap,point i e,point j a]

def Central (x w : I → ℝ) (d : ℝ) :=
  ∑ i with |x i| < radius d, w i ≤ 2

theorem near_gap (hk : 2 ≤ k) (lo : 0 ≤ d) (hi : d ≤ 3/40) (h : Majorant k B)
    (pack : Packed x w (1+d)) (p : ∀ i, 0 ≤ w i) (c : Central x w d) (b : Near x w d) :
    (∑ i, w i * kernel k (x i)) + d/1000*kernel (k-2) 1 ≤ B := by
  let m i := max cutoff |x i|
  let t := kernel k cutoff
  let q i := kernel k (x i) - kernel k (m i)
  have nonneg (i) : 0 ≤ q i := by
    have h : |x i| ≤ |m i| := (le_max_right _ _).trans (le_abs_self _)
    exact sub_nonneg.mpr ((decay (by linarith) (abs_nonneg _) h).trans (reflect _ _).le)
  have inside (i) (e : 0 < q i) : |x i| < cutoff := by
    by_contra! a
    simp [q,m,max_eq_right a,reflect] at e
  have s (i) (e : 0 < q i) : q i + t ≤ kernel k (x i) := by
    simp [q,t,m,max_eq_left (inside i e).le]
  have cap : ∑ i with 0 < q i, w i ≤ 2 := by
    apply le_trans _ c
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => p i)
    intro i u
    apply mem_filter.mpr
    refine ⟨mem_univ i,?_⟩
    have z := inside i (mem_filter.mp u).2
    unfold cutoff at z
    unfold radius
    linarith
  have u : t = G cutoff * kernel (k-2) cutoff := tilt _ _
  have mul := decay (sub_nonneg.mpr hk) zero_le_one
    (cutoff_pos.le.trans (le_abs_self cutoff))
  have ne := slice hk lo (by linarith : d ≤ 1/3) h pack p q t
    (u.le.trans (mul_le_mul_of_nonneg_left mul (positive _).le)) cap nonneg s
  have extra : ∑ i, w i*kernel k (m i) ≤ 2*t + rest d*kernel (k-2) 1 := by
    have first : ∑ i, w i*kernel k (m i) ≤
        (∑ i, w i*G (m i)) * kernel (k-2) cutoff := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [tilt,← mul_assoc]
      have y := cutoff_pos
      exact mul_le_mul_of_nonneg_left (decay (sub_nonneg.mpr hk) (by linarith)
        ((le_max_left _ _).trans (le_abs_self _))) (mul_nonneg (p i) (positive _).le)
    apply first.trans
    have a := mul_le_mul_of_nonneg_right (truncated p b) (gpos (k-2) cutoff).le
    have z := mul_le_mul (cutoff_small lo hi) mul (gpos _ _).le (small lo (by linarith)).1
    rw [u]
    unfold m
    linarith only [a,z]
  unfold q gain at ne
  unfold rest at extra
  simp only [mul_sub,sum_sub_distrib] at ne
  linarith only [ne,extra]

theorem far_gap (hk : 2 ≤ k) (lo : 3/40 ≤ d) (hi : d ≤ 1/3) (h : Majorant k B)
    (pack : Packed x w (1+d)) (p : ∀ i, 0 ≤ w i) (c : Central x w d) :
    (∑ i, w i * kernel k (x i)) + d/1000*kernel (k-2) 1 ≤ B := by
  let f i := |x i| < radius d
  let q i := if f i then kernel k (x i) else 0
  have u (i) : 0 < q i ↔ f i := by
    unfold q
    by_cases a : f i
    · simp [a,gpos]
    · simp [a]
  have nz (i) : 0 ≤ q i := by unfold q; split; exact (gpos _ _).le; exact le_rfl
  have bound := slice hk (by linarith) hi h pack p q 0
    (mul_nonneg (positive _).le (gpos _ _).le) (by simpa only [u] using c)
    nz (by intro i e; simp [q,(u i).mp e])
  have a : 4/3 ≤ radius d := by unfold radius;linarith
  let s := univ.filter (fun i => ¬ f i)
  have z := (outer (by linarith : 1 ≤ 1+d) s x w pack p a
    (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)).trans (cutoff_large lo hi)
  have v : ∑ i ∈ s, w i * kernel k (x i) ≤ rest d*kernel (k-2) 1 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right z (gpos _ _).le)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have d' : radius d ≤ |x i| := le_of_not_gt (mem_filter.mp hi).2
    rw [tilt,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay (sub_nonneg.mpr hk) zero_le_one
      (by linarith)) (mul_nonneg (p i) (positive _).le)
  simp only [q,mul_ite,mul_zero,← sum_filter,gain] at bound
  unfold rest s at v
  rw [← sum_filter_add_sum_filter_not univ f]
  linarith only [bound,v]

theorem gaussian (hk : 2 ≤ k) (lo : 0 ≤ d) (hi : d ≤ 1/3) (h : Majorant k B)
    (pack : Packed x w (1+d)) (p : ∀ i, 0 ≤ w i) (c : Central x w d)
    (b : d ≤ 3/40 → Near x w d) :
    (∑ i, w i * kernel k (x i)) + d/1000*kernel (k-2) 1 ≤ B := by
  rcases le_total d (3/40) with u|u
  · exact near_gap hk lo u h pack p c (b u)
  · exact far_gap hk u hi h pack p c

end
end ModularTime.Mixed
