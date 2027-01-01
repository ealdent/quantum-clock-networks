import ClockFlow.GroundRotate

/-! If there is just one most likely register ray, stationarity
under an additive charge forces that ray into one charge level. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexConjugate
variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L]
  {e : I → ℝ} {f : L → ℝ} {G : Obs (L × I)} {v : L → ℂ}

def sole (G : Obs (L × I)) (v : L → ℂ) :=
  Maximum G v ∧ ∀ w, Maximum G w → ∃ c : ℂ, w = c • v

theorem expand_mass (G : Obs (L × I)) (v : L → ℂ) :
    mass G (port I v) = ∑ i, ∑ l, ∑ k, conj (v k) * G (k,i) (l,i) * v l := by
  simp [mass,trace,Matrix.mul_apply,Fintype.sum_prod_type,port,one_apply,
    apply_ite conj,ite_mul,mul_ite,Finset.sum_mul]

def changed (f : L → ℝ) (q : ℝ) (v : L → ℂ) (l : L) :=
  if f l = q then v l else -v l

theorem phase_mass (a : Across (total e f) (total e f) G) (q : ℝ) (v : L → ℂ) :
    mass G (port I (changed f q v)) = mass G (port I v) := by
  rw [expand_mass,expand_mass]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  by_cases z : G (k,i) (l,i) = 0
  · simp [z]
  have eq : f k + e i = f l + e i := a (k,i) (l,i) z
  by_cases c : f l = q <;> simp [changed,add_right_cancel eq,c]

theorem single_charge (a : Across (total e f) (total e f) G) (s : sole G v) :
    ∃ q : ℝ, ∀ l, v l ≠ 0 → f l = q := by
  have p : ∃ j, v j ≠ 0 := by
    by_contra! k
    have n := s.1.1
    simp [bracket,k] at n
  obtain ⟨j,t⟩ := p
  refine ⟨f j,fun l n => ?_⟩
  by_contra h
  have u : Maximum G (changed f (f j) v) := by
    refine ⟨?_,fun w m => ?_⟩
    · rw [← s.1.1,bracket,bracket]
      apply sum_congr rfl
      intro k _
      by_cases b : f k = f j <;> simp [changed,b]
    rw [phase_mass a]
    exact s.1.2 w m
  obtain ⟨c,d⟩ := s.2 _ u
  have r : c=1 := by
    apply mul_right_cancel₀ t
    simpa [changed] using (congrFun d j).symm
  have b : -v l = v l := by simpa [changed,h,r] using congrFun d l
  exact n (by linear_combination -b/2)

end ClockFlow.GroundRelation
