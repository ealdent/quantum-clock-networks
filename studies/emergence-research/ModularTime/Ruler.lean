import ModularTime.Agreement

/-! A ruler from a bare metric orbit. No parameter correspondence,
nonreturn, length, differentiability, dynamics or dimension premise. -/
namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}

theorem scale (p : Dial f) (q : Dial g) (seen : range f ⊆ range g)
    (z : f 0 = g 0) : ∃ c : ℝ, c ≠ 0 ∧ ∀ t, f t = g (c*t) := by
  have r := coherent p q seen z
  obtain ⟨d,l,sep⟩ := q.gap
  obtain ⟨a,e,h⟩ := short p q seen r (d/3) (by positivity)
  obtain ⟨s,v,b⟩ := h a ⟨e.le,le_rfl⟩
  let c := s/a
  have ca : c*a = s := div_mul_cancel₀ _ e.ne'
  have ha : a ∈ agrees r z c := by
    change f a = g (c*a)
    rw [ca,v]
  have dense : Dense (agrees r z c : Set ℝ) := by
    apply AddSubgroup.dense_of_no_min
    · intro k
      rw [k] at ha
      exact e.ne' ha
    rintro ⟨t,⟨ht,pt⟩,small⟩
    have le := small (show a ∈ {x | x ∈ agrees r z c ∧ 0 < x} from ⟨ha,e⟩)
    obtain ⟨y,j,k⟩ := h (t/2) ⟨by positivity,by linarith⟩
    have bound : |c*t| ≤ d/3 := by
      have m := mul_le_mul_of_nonneg_left le (abs_nonneg c)
      rw [← ca,abs_mul,abs_of_pos e] at b
      rw [abs_mul,abs_of_pos pt]
      exact m.trans b
    have two := r.add z _ _ _ _ j j
    rw [add_halves] at two
    have u : y+y = c*t :=
      sep _ _ ((abs_sub _ _).trans (by linarith [abs_add_le y y]))
        (two.symm.trans ht)
    have mid : t/2 ∈ agrees r z c := by
      change f (t/2) = g (c*(t/2))
      rw [j,show c*(t/2)=y by linarith]
    exact (not_lt.mpr (small (show t/2 ∈ {x | x ∈ agrees r z c ∧ 0 < x} from
      ⟨mid,by positivity⟩))) (by linarith)
  have all : ∀ t, f t = g (c*t) := fun t =>
    (isClosed_eq p.cont (q.cont.comp (continuous_const.mul continuous_id))).closure_subset
      (dense t)
  refine ⟨c,?_,all⟩
  intro no
  obtain ⟨x,m⟩ := p.live
  exact m (by rw [all x,no,zero_mul,z])

theorem Dial.shift (p : Dial f) (x : ℝ) : Dial (fun t => f (x+t)) where
  cont := p.cont.comp (continuous_const.add continuous_id)
  move t s r := by simp only [← add_assoc,p.move]
  live := by
    obtain ⟨t,k⟩ := p.live
    refine ⟨t,fun u => k ?_⟩
    have a := p.slide u (-x)
    simpa only [add_comm x,add_neg_cancel_right] using a

/-- The whole range of one admissible clock cannot be a proper
subset of another. A single change of origin, unit and orientation
relates the maps. This includes clocks with exact periods. -/
theorem ruler (p : Dial f) (q : Dial g) (seen : range f ⊆ range g)
    (x y : ℝ) (e : f x = g y) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t, f t = g (y+c*(t-x)) := by
  have h : range (fun t => f (x+t)) ⊆ range (fun t => g (y+t)) := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨b,k⟩ := seen (mem_range_self (x+t))
    exact ⟨b-y,by simpa only [add_sub_cancel] using k⟩
  obtain ⟨c,m,b⟩ := scale (p.shift x) (q.shift y) h (by simpa using e)
  exact ⟨c,m,fun t => by simpa only [add_sub_cancel] using b (t-x)⟩

end
end ModularTime.Ruler
