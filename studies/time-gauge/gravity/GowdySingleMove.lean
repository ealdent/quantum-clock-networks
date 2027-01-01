import GowdySingleJac

/-! # Strict increase of terminal velocity along a local level curve of position

An intermediate value argument suffices. We need no inverse-function
claim at the degenerate diagonal.
-/
noncomputable section
namespace ADM.Gowdy.Single.Near
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set

attribute [local irreducible] a b c d μ

theorem diagonal_cross {S : Set Pair} (hc : Convex ℝ S) (hs : ∀ z ∈ S, Positive z)
    (hd : ∀ z ∈ S, 0 < d z) (hj : ∀ z ∈ S, ∀ u ∈ S, jac z u < 0)
    {x y : Pair} (hx : x ∈ S) (hy : y ∈ S) (he : b x = b y) (hl : x.1 < y.1) :
    d x < d y := by
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := differences hc hs hx hy
  rw [he,sub_self,eq_comm,mul_eq_zero] at ep
  have hk := freq_pos 0
  have h := sub_eq_zero.mp (ep.resolve_left hk.ne')
  have e : d p * (d y - d x) = -freq 0 * jac p q * (y.1-x.1) := by
    rw [eq]
    unfold jac
    linear_combination -freq 0 * μ q * b q * h
  apply sub_pos.mp
  exact pos_of_mul_pos_right
    (e.symm ▸ mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hk) (hj p hp q hq))
      (sub_pos.mpr hl)) (hd p hp).le

namespace Box
variable (B : Box)

theorem local_increase {x : Pair} (hx : x ∈ B.region) (hn : x.1 ≠ x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ B.region, dist y x < ε → b x = b y → x.1 < y.1 → d x < d y := by
  have he : ∀ᶠ p : Pair × Pair in 𝓝 (x,x), jac p.1 p.2 < 0 :=
    (jac_cont (B.pos _ hx)).eventually (gt_mem_nhds (B.jac_neg hx hn))
  obtain ⟨ε,hε,hc⟩ := Metric.mem_nhds_iff.mp he
  let S := B.region ∩ Metric.ball x ε
  have hj : ∀ u ∈ S, ∀ v ∈ S, jac u v < 0 := by
    intro u hu v hv
    exact hc (show (u,v) ∈ Metric.ball (x,x) ε by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt hu.2 hv.2)
  refine ⟨ε,hε,fun y hy hy' he hl => ?_⟩
  exact diagonal_cross (B.convex.inter (convex_ball _ _)) (fun _ h => B.pos _ h.1)
    (fun _ h => (B.regular _ h.1).2.2) hj ⟨hx,Metric.mem_ball_self hε⟩ ⟨hy,hy'⟩ he hl

private theorem down {x : Pair} {η : ℝ} (hp : 0 < η)
    (hx : x ∈ B.region) (hy : (x.1+η,x.2) ∈ B.region) : b (x.1+η,x.2) < b x := by
  obtain ⟨p,hp',e⟩ := (differences B.convex B.pos hx hy).1
  apply sub_neg.mp
  rw [e]
  simp only [sub_self,mul_zero,add_sub_cancel_left,zero_sub]
  exact mul_neg_of_pos_of_neg (freq_pos _) (neg_neg_of_pos (mul_pos (B.regular p hp').2.1 hp))

private theorem up {x : Pair} {η : ℝ} (hp : 0 < η)
    (hx : x ∈ B.region) (hy : (x.1,x.2+η) ∈ B.region) : b x < b (x.1,x.2+η) := by
  obtain ⟨p,hp',e⟩ := (differences B.convex B.pos hx hy).1
  apply sub_pos.mp
  rw [e]
  simp only [sub_self,mul_zero,add_sub_cancel_left,sub_zero]
  exact mul_pos (freq_pos _) (mul_pos (B.regular p hp').2.2 hp)

theorem advance {x y : Pair} (hx : x ∈ B.region) (hy : y ∈ B.region)
    (he : b x = b y) (hn : b x ≠ 0) (hl : x.1 < y.1) :
    ∃ w ∈ Icc x y, b w = b x ∧ d x < d w := by
  have hne : x.1 ≠ x.2 := by
    obtain ⟨_,_,ha⟩ := B.b_factor hx
    intro h
    exact hn (by rw [ha,h,sub_self,mul_zero])
  have ht : x.2 < y.2 := by
    obtain ⟨L,hL,e⟩ := B.equal_b hx hy he
    exact sub_pos.mp (e.symm ▸ mul_pos hL (sub_pos.mpr hl))
  obtain ⟨ε,hε,hmove⟩ := B.local_increase hx hne
  obtain ⟨η,hη,hh⟩ := exists_between (lt_min hε (lt_min (sub_pos.mpr hl) (sub_pos.mpr ht)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hh).2
  have hηε := (lt_min_iff.mp hh).1
  let u : Pair := (x.1+η,x.2)
  let v : Pair := (x.1,x.2+η)
  let S := Icc x y ∩ Metric.ball x ε
  have hu : u ∈ S := by
    refine ⟨⟨⟨?_,le_rfl⟩,⟨?_,ht.le⟩⟩,?_⟩
    · exact le_add_of_nonneg_right hη.le
    · change x.1 + η ≤ y.1; linarith only [h₁]
    · simp only [u,Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,add_sub_cancel_left,
        sub_self,abs_zero,abs_of_pos hη]
      exact ⟨hηε,hε⟩
  have hv : v ∈ S := by
    refine ⟨⟨⟨le_rfl,?_⟩,⟨hl.le,?_⟩⟩,?_⟩
    · exact le_add_of_nonneg_right hη.le
    · change x.2 + η ≤ y.2; linarith only [h₂]
    · simp only [v,Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,add_sub_cancel_left,
        sub_self,abs_zero,abs_of_pos hη]
      exact ⟨hε,hηε⟩
  have hconv : Convex ℝ (Icc x y) := by
    rw [Icc_prod_eq]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hline (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : line u v r ∈ S :=
    (hconv.inter (convex_ball x ε)).add_smul_sub_mem hu hv hr
  have hcont : ContinuousOn (fun r => b (line u v r)) (Icc (0:ℝ) 1) := by
    intro r hr
    have hm := B.rectangle hx hy (hline r hr).1
    have hb : ContinuousAt b (line u v r) := by
      unfold b
      exact (trans_cont 0 (B.pos _ hm)).2.1
    exact (hb.comp (show Continuous (line u v) by unfold line; fun_prop).continuousAt).continuousWithinAt
  have hstart : b u < b x := B.down hη hx (B.rectangle hx hy hu.1)
  have hfinish : b x < b v := B.up hη hx (B.rectangle hx hy hv.1)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc zero_le_one hcont
    (show b x ∈ Icc (b (line u v 0)) (b (line u v 1)) by
      rw [line_zero,line_one]; exact ⟨hstart.le,hfinish.le⟩)
  have hr' : r < 1 := hr.2.lt_of_ne (by
    intro e
    simp only [e,line_one] at er
    exact hfinish.ne er.symm)
  have hs : x.1 < (line u v r).1 := by
    change x.1 < x.1 + η + r * (x.1 - (x.1 + η))
    nlinarith only [mul_pos hη (sub_pos.mpr hr')]
  have hw := hline r hr
  exact ⟨_,hw.1,er,hmove _ (B.rectangle hx hy hw.1) hw.2 er.symm hs⟩

end Box

#print axioms Box.local_increase
#print axioms Box.advance

end ADM.Gowdy.Single.Near
