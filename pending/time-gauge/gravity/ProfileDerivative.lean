import ProfileScale

/-! # Metric scaling to first order in every cylinder-polynomial matrix element -/
noncomputable section
namespace ADM.Quantum.ProfileScale
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open HalfFock.Variance (rescale_field rescale_val)
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {G : L → Prop} (g : Graded G) (S : ↥(domain G) →ₗ[ℂ] P)

structure Projected (S : ↥(domain G) →ₗ[ℂ] P) : Prop where
  unit : S (start _) = 1
  step : ∀ {a} (ha : G a), (∀ q, S (Weight.insert ha q) = 0) ∨
    (Eigen a (3/4) ∧ ∃ x : P, (∀ t, HalfFock.Variance.rescale t x = (t:ℂ) • x) ∧
       ∀ q, S (Weight.insert ha q) = x * S q)

def stretch (s : ℝ) := 1 + (3/4:ℝ) * s

theorem stretch_zero : stretch 0 = 1 := by simp [stretch]

theorem stretch_deriv :
    HasDerivAt (fun s => (stretch s : ℂ)) ((3/4:ℝ):ℂ) (0:ℝ) := by
  have e : HasDerivAt stretch (3/4:ℝ) 0 := by
    simpa only [stretch,mul_one] using (((hasDerivAt_id' (0:ℝ)).const_mul (3/4:ℝ)).const_add 1)
  exact e.ofReal_comp

theorem unchanged (p : P) : HalfFock.Variance.rescale (stretch 0) p = p := by
  apply HalfFock.ext
  intro h
  rw [HalfFock.Variance.rescale_val,stretch_zero,one_smul]

def Response (p : domain G) : Prop := ∀ F : P →ₗ[ℂ] ℂ,
  HasDerivAt (fun s => F (HalfFock.Variance.rescale (stretch s) (S p)))
    (F (S (metricRate g p))) (0:ℝ)

theorem Response.insert {p : domain G} (hp : Response g S p) {a : L} (ha : G a)
    (e : Eigen a (3/4)) (x : P) (hx : ∀ t, HalfFock.Variance.rescale t x = (t:ℂ) • x)
    (ex : ∀ q, S (Weight.insert ha q) = x * S q) :
    Response g S (Weight.insert ha p) := by
  intro F
  have h := stretch_deriv.mul (hp (F.comp (LinearMap.mul ℂ P x)))
  rw [unchanged,stretch_zero,Complex.ofReal_one,one_mul] at h
  simp only [LinearMap.comp_apply] at h
  simp only [rate_step g ha e,map_add,map_smul,ex,map_mul,hx,smul_mul_assoc,smul_eq_mul]
  exact h

theorem response (hS : Projected S) (p : domain G) : Response g S p := by
  refine Weight.induction (Response g S) ?_ ?_ ?_ ?_ p
  · intro F
    simp only [rate_start,map_zero,hS.unit,map_one]
    exact hasDerivAt_const _ _
  · intro x y h k F
    simp only [map_add]
    exact (h F).add (k F)
  · intro z x h F
    simp only [map_smul,smul_eq_mul]
    exact (h F).const_mul z
  · intro a ha q h
    rcases hS.step ha with k | ⟨e,x,hx,ex⟩
    · intro F
      obtain ⟨d,e⟩ := g ha
      simp only [rate_step g ha e,map_add,map_smul,k,map_zero,smul_zero,add_zero]
      exact hasDerivAt_const _ _
    · exact h.insert g S ha e x hx ex

#print axioms stretch_deriv
#print axioms Response.insert
#print axioms response
end ADM.Quantum.ProfileScale
