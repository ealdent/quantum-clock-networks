import ModularTime.Sheets

namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X} {d : ℝ}

/-- Two readings have representatives separated by at most d. -/
def CloseDates (f : ℝ → X) (d : ℝ) (x y : X) : Prop :=
  ∃ s t, f s = x ∧ f t = y ∧ |s-t| ≤ d

variable {x y z : X}

omit [MetricSpace X] in
theorem CloseDates.swap (a : CloseDates f d x y) : CloseDates f d y x := by
  obtain ⟨s,t,u,v,w⟩ := a
  exact ⟨t,s,v,u,(abs_sub_comm t s).le.trans w⟩

theorem CloseDates.of_date (p : Dial f) {s : ℝ}
    (a : CloseDates f d (f s) y) : ∃ t, f t = y ∧ |s-t| ≤ d := by
  obtain ⟨u,t,e,v,w⟩ := a
  refine ⟨t+(s-u),?_,?_⟩
  · have h := p.slide e (t-u)
    rw [show u+(t-u) = t by ring,show s+(t-u) = t+(s-u) by ring] at h
    exact h.symm.trans v
  rwa [show s-(t+(s-u)) = u-t by ring]

theorem CloseDates.join (p : Dial f)
    (a : CloseDates f d x y) (b : CloseDates f d y z) : CloseDates f (2*d) x z := by
  obtain ⟨s,t,u,rfl,w⟩ := a
  obtain ⟨r,v,e⟩ := b.of_date p
  exact ⟨s,r,u,v,by linarith [abs_sub_le s t r]⟩

theorem short_set (p : Dial f) (s : ℝ) :
    {y | CloseDates f d (f s) y} = f '' Icc (s-d) (s+d) := by
  ext y
  constructor
  · intro u
    obtain ⟨t,m,h⟩ := CloseDates.of_date p u
    exact ⟨t,⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩,m⟩
  rintro ⟨t,⟨l,r⟩,rfl⟩
  exact ⟨s,t,rfl,rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Every sufficiently close pair at separation ≤ 2d has separation ≤ d.
The absolute size of d can be taken arbitrarily small. -/
theorem buffer (p : Dial f) (pos : 0 < d)
    (sep : ∀ s t, |s-t| ≤ 2*d → f s = f t → s = t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist x y < ε → CloseDates f (2*d) x y →
      CloseDates f d x y := by
  let K := Icc d (2*d) ∪ Icc (-(2*d)) (-d)
  have k : IsCompact K := isCompact_Icc.union isCompact_Icc
  have mem (t : ℝ) : t ∈ K ↔ d ≤ |t| ∧ |t| ≤ 2*d := by
    change (d ≤ t ∧ t ≤ 2*d) ∨ (-(2*d) ≤ t ∧ t ≤ -d) ↔ _
    rw [le_abs,abs_le]
    constructor
    · rintro (⟨h,j⟩|⟨h,j⟩)
      · exact ⟨Or.inl h,by linarith,j⟩
      exact ⟨Or.inr (by linarith),h,by linarith⟩
    rintro ⟨h|h,l,r⟩
    · exact Or.inl ⟨h,r⟩
    exact Or.inr ⟨l,by linarith⟩
  have notin : f 0 ∉ f '' K := by
    rintro ⟨t,h,e⟩
    have w := (mem t).mp h
    have t0 := sep t 0 (by simpa only [sub_zero] using w.2) e
    simp [t0,pos.not_ge] at w
  obtain ⟨ε,l,h⟩ := Metric.isOpen_iff.mp (k.image p.cont).isClosed.isOpen_compl _ notin
  refine ⟨ε,l,?_⟩
  rintro _ _ u ⟨s,t,rfl,rfl,b⟩
  refine ⟨s,t,rfl,rfl,le_of_not_gt fun a => ?_⟩
  exact h (by rw [mem_ball,p.sub];exact u)
    ⟨s-t,(mem _).mpr ⟨a.le,b⟩,rfl⟩
end
end ModularTime.Ruler
