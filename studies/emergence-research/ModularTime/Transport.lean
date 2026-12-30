import ModularTime.Level

/-! Moving along one clock by a fixed elapsed time acts as a
translation on the second clock. No continuity is imposed on the
chosen labels of the matches. -/
namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}

variable {u : ℝ → ℝ}

theorem Dial.pick (p : Dial f) (g : ℝ → X) (ε : ℝ) (e : 0 < ε) :
    ∃ h ∈ Ioo 0 ε, dist (f h) (f 0) ∉ listed g := by
  obtain ⟨d,l,gap⟩ := p.gap
  let r := min (ε/2) d
  have rp : 0 < r := lt_min (by positivity) l
  have m : 0 < dist (f r) (f 0) := dist_pos.mpr fun eq =>
    rp.ne' (gap _ _ (by rw [sub_zero,abs_of_pos rp];exact min_le_right _ _) eq)
  have dense : Dense (listed g)ᶜ := (countable_range _).dense_compl ℝ
  obtain ⟨z,k,a,b⟩ := dense.exists_between m
  obtain ⟨h,⟨lo,hi⟩,eq⟩ := intermediate_value_Icc rp.le
    (p.cont.dist (continuous_const (y := f 0))).continuousOn
    (show z ∈ Icc (dist (f 0) (f 0)) (dist (f r) (f 0)) from ⟨by simpa using a.le,b.le⟩)
  change dist (f h) (f 0) = z at eq
  refine ⟨h,⟨lo.lt_of_ne ?_,by linarith [min_le_left (ε/2) d]⟩,by rw [eq]; exact k⟩
  intro v
  rw [← v,dist_self] at eq
  exact a.ne eq

theorem difference (q : Dial g) (a b : ℝ → ℝ)
    (ca : Continuous (fun t => g (a t))) (cb : Continuous (fun t => g (b t))) :
    Continuous (fun t => g (a t-b t)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have s := (tendsto_iff_dist_tendsto_zero.mp (ca.tendsto x)).add
    (tendsto_iff_dist_tendsto_zero.mp (cb.tendsto x))
  rw [add_zero] at s
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) s
  refine (dist_triangle _ (g (a x-b t)) _).trans ?_
  simp only [sub_eq_add_neg,q.move]
  rw [add_comm (a x) (-b t),add_comm (a x) (-b x),q.move,← q.sub (-b t) (-b x),
    neg_sub_neg, q.sub, dist_comm (g (b x))]

def shifts (q : Dial g) (w : ∀ t, f t = g (u t)) : AddSubgroup ℝ where
  carrier := {h | ∃ r, ∀ t, f (t+h) = g (u t+r)}
  zero_mem' := ⟨0,by simp [w]⟩
  add_mem' := by
    rintro a b ⟨r,m⟩ ⟨s,n⟩
    refine ⟨r+s,fun t => ?_⟩
    rw [← add_assoc,n,← add_assoc]
    exact q.slide ((w _).symm.trans (m _)) _
  neg_mem' := by
    rintro a ⟨r,m⟩
    refine ⟨-r,fun t => ?_⟩
    have h := q.slide ((w _).symm.trans (m (t+ -a))) (-r)
    rw [neg_add_cancel_right,add_neg_cancel_right] at h
    exact (w _).trans h.symm

theorem compatible (p : Dial f) (q : Dial g) (w : ∀ t, f t = g (u t)) (z : f 0 = g 0) :
    ∀ t h, g (u (t+h)-u t) = f h := by
  have den : Dense (shifts q w : Set ℝ) := by
    apply AddSubgroup.dense_of_not_isolated_zero
    intro ε pos
    obtain ⟨h,a,k⟩ := p.pick g ε pos
    have c : Continuous (fun t => g (u t)) := p.cont.congr w
    have d := difference q (fun t => u (t+h)) u (c.comp (continuous_id.add continuous_const)) c
    have l : ∀ t, g (u (t+h)-u t) = g (u (0+h)-u 0) := by
      apply level q k d
      · rintro _ ⟨i,rfl⟩
        exact mem_range_self _
      intro t
      rw [q.sub,← w,← w,add_comm t h,← p.move h 0 t,zero_add]
    refine ⟨h,⟨u (0+h)-u 0,fun t => ?_⟩,a⟩
    rw [w]
    have m := q.slide (l t) (u t)
    rw [sub_add_cancel,add_comm (u (0+h)-u 0)] at m
    exact m
  intro t
  have c : Continuous (fun v => g (u v)) := p.cont.congr w
  have d := difference q (fun h => u (t+h)) (fun _ => u t)
    (c.comp (continuous_const.add continuous_id)) continuous_const
  have m : ∀ h ∈ shifts q w, g (u (t+h)-u t) = f h := by
    rintro h ⟨r,e⟩
    have n := q.slide ((w _).symm.trans (e t)) (-u t)
    have b := q.slide ((w 0).symm.trans z) r
    rw [add_comm (u t),add_neg_cancel_right] at n
    rw [zero_add] at b
    rw [sub_eq_add_neg,n,← b,← e,zero_add]
  exact fun h => (isClosed_eq d p.cont).closure_subset (closure_mono
    (show (shifts q w : Set ℝ) ⊆ {h | g (u (t+h)-u t) = f h} from fun _ => m _) (den h))

end
end ModularTime.Ruler
