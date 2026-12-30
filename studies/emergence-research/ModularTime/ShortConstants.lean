import ModularTime.TriangleRecovery

namespace ModularTime.Zoom
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
/-! Exact coefficients of the concentration inequalities for three
and four dates, including the gain from additional comparisons. -/
variable {x y z b : ℝ}

def two (x y : ℝ) := |2*y| ≤ 1 ∧ |2*x+y| ≤ 1
def three (x y z : ℝ) := |2*z| ≤ 1 ∧ |2*x+y| ≤ 1 ∧ |x+y+z| ≤ 1

/-- Residual two-by-two moment matrix after removing an atom at zero. -/
def allowed (x y z b : ℝ) := 0 ≤ b ∧
  |(7*x-4*y+z)-b| ≤ -8*x+2*y-b

theorem first : IsGreatest {b : ℝ | ∃ x y, two x y ∧ b = -8*x+2*y} 7 := by
  refine ⟨⟨-3/4,1/2,by norm_num [two]⟩,?_⟩
  rintro _ ⟨x,y,h,rfl⟩
  linarith [abs_le.mp h.1,abs_le.mp h.2]

theorem all_first : IsGreatest {b : ℝ | ∃ x y, two x y ∧ |2*x| ≤ 1 ∧ b = -8*x+2*y} 5 := by
  refine ⟨⟨-1/2,1/2,by norm_num [two]⟩,?_⟩
  rintro _ ⟨x,y,h,e,rfl⟩
  linarith [abs_le.mp h.1,abs_le.mp e]

theorem next : IsGreatest {b : ℝ | ∃ x y z, three x y z ∧ allowed x y z b} (8/9) := by
  refine ⟨⟨-13/54,-14/27,1/2,by norm_num [three,allowed]⟩,?_⟩
  rintro b ⟨x,y,z,h,w⟩
  linarith [abs_le.mp h.1,abs_le.mp h.2.1,abs_le.mp w.2]

theorem all_next : IsGreatest {b : ℝ | ∃ x y z, three x y z ∧
    |2*x| ≤ 1 ∧ |2*y| ≤ 1 ∧ allowed x y z b} (7/8) := by
  refine ⟨⟨-1/4,-1/2,1/2,by norm_num [three,allowed]⟩,?_⟩
  rintro b ⟨x,y,z,h,_,e,w⟩
  linarith [abs_le.mp h.1,abs_le.mp h.2.1,abs_le.mp e,abs_le.mp w.2]

/-- Restricting the positive auxiliary measure to the atom at zero
would give a strictly weaker result on the full four-date design. -/
theorem one_atom : IsGreatest {b : ℝ | ∃ x y z, three x y z ∧
    |2*x| ≤ 1 ∧ |2*y| ≤ 1 ∧ b = -8*x+2*y ∧ b = 7*x-4*y+z} (13/15) := by
  refine ⟨⟨-7/30,-1/2,1/2,by norm_num [three]⟩,?_⟩
  rintro b ⟨x,y,z,h,_,e,l,r⟩
  linarith [abs_le.mp h.1,abs_le.mp e]

theorem last : IsGreatest {b : ℝ | ∃ x y z, three x y z ∧ b = -30*x+12*y-2*z} 124 := by
  refine ⟨⟨-5/2,4,-1/2,by norm_num [three]⟩,?_⟩
  rintro _ ⟨x,y,z,h,rfl⟩
  linarith [abs_le.mp h.1,abs_le.mp h.2.1,abs_le.mp h.2.2]

theorem all_last : IsGreatest {b : ℝ | ∃ x y z, three x y z ∧
    |2*x| ≤ 1 ∧ |2*y| ≤ 1 ∧ b = -30*x+12*y-2*z} 22 := by
  refine ⟨⟨-1/2,1/2,-1/2,by norm_num [three]⟩,?_⟩
  rintro _ ⟨x,y,z,h,e,f,rfl⟩
  linarith [abs_le.mp h.1,abs_le.mp e,abs_le.mp f]
end
end ModularTime.Zoom
