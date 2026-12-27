import Frontiers.path_capacity.extensions.GaussianScale

/-! Every Gaussian with coefficient at least two is dominated by a pair at distance one. Equality requires just two occupied frequencies. -/
namespace ClockStationary
open Real Finset
noncomputable section

variable {K I : Type} [Fintype K] {A : Dates K} {x : I → ℝ}

theorem tail_loss {a b c : I} (h : zeros A x) (s : Finset I)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : |x a| ≤ |x c|) (hb : |x b| ≤ |x c|)
    (p : ∀ i ∈ s, |x c| ≤ |x i|) :
    1 ≤ |x c| ∧ ∃ r, 0 ≤ r ∧ 1+r ≤ |x a-x b| ∧ (∑ i ∈ s, G (x i)) < penalty r := by
  obtain ⟨n,u⟩ := h a b ab
  obtain ⟨d,v⟩ := h c b bc.symm
  obtain ⟨e,w⟩ := h c a ac.symm
  have z := tails s x (separated A x h s) (r := |x c|)
  rcases A.triple ha hb le_rfl n e.symm d.symm u v w with hr|⟨hr,g⟩
  · have q := A.repel ha hb le_rfl (by linarith) n u v w
    exact ⟨by linarith,1/(12*|x c|),by positivity,by linarith,
      (z (by linarith) p).trans_lt (tail_close hr)⟩
  exact ⟨by linarith,1/3,by norm_num,by linarith,(z hr p).trans_lt (tail_far hr)⟩

theorem compression [Fintype I] (h : zeros A x) {k : ℝ} (hk : 2 ≤ k) :
    ∃ u v, u+v = 1 ∧ (∑ i, kernel k (x i)) ≤ kernel k u + kernel k v ∧
      ((∑ i, kernel k (x i)) = kernel k u + kernel k v → Fintype.card I = 2) := by
  classical
  have small : (∑ i, kernel k (x i)) ≤ 1 →
      ∃ u v, u+v = 1 ∧ (∑ i, kernel k (x i)) ≤ kernel k u + kernel k v ∧
      ((∑ i, kernel k (x i)) = kernel k u + kernel k v → Fintype.card I = 2) := by
    intro z
    have m : 1 < kernel k 0 + kernel k 1 := by simp [kernel,Real.exp_pos]
    exact ⟨0,1,zero_add _,z.trans m.le,fun r => ((z.trans_lt m).ne r).elim⟩
  rcases (univ : Finset I).eq_empty_or_nonempty with u|u
  · exact small (by rw [u,sum_empty];norm_num)
  obtain ⟨a,ha,ma⟩ := univ.exists_min_image (fun i => |x i|) u
  rcases (univ.erase a).eq_empty_or_nonempty with v|v
  · apply small
    rw [← univ.add_sum_erase _ ha,v,sum_empty,add_zero]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  obtain ⟨b,hb,mb⟩ := (univ.erase a).exists_min_image (fun i => |x i|) v
  have ab := (mem_erase.mp hb).1.symm
  have gap := A.pair (h a b ab).1 (h a b ab).2
  obtain ⟨u,v,m,B⟩ := compress hk (ma b (mem_univ b)) gap
  refine ⟨u,v,m,?_⟩
  rw [← univ.add_sum_erase _ ha,← (univ.erase a).add_sum_erase _ hb,← add_assoc]
  rcases ((univ.erase a).erase b).eq_empty_or_nonempty with j|j
  · have l := card_erase_add_one ha
    have r := card_erase_add_one hb
    rw [j,card_empty] at r
    rw [r.symm,card_univ] at l
    rw [j,sum_empty,add_zero]
    exact ⟨by simpa [penalty] using B 0 le_rfl (by simpa),fun _ => l.symm⟩
  obtain ⟨c,hc,mc⟩ := ((univ.erase a).erase b).exists_min_image (fun i => |x i|) j
  obtain ⟨bc,tc⟩ := mem_erase.mp hc
  obtain ⟨one,r,lo,g,loss⟩ := tail_loss h _ ab (mem_erase.mp tc).1.symm bc.symm
    (ma c (mem_univ c)) (mb c tc) mc
  have z := (scale_tail hk _ x (fun i hi => one.trans (mc i hi))).trans_lt
    (mul_lt_mul_of_pos_right loss (exp_pos _))
  have y := lt_of_lt_of_le (add_lt_add_left z _) (B r lo g)
  exact ⟨y.le,fun j => (y.ne j).elim⟩

end
end ClockStationary
