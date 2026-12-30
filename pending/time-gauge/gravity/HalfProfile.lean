import HalfProjection

/-! # All positive half-density profiles occur on actual smooth metrics

The scalar is fixed only for this separation argument. The operators
continue to act on the unrestricted metric and scalar variables. -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 980000

def Positive (h : R) := ∀ x, 0 < eval x h
def profileMetric (h : R) : Tensor R :=
  fun i j => if i = j then (if i = 0 then h^4 else 1) else 0

theorem profile_det (h : R) : det (profileMetric h) = h^4 := by
  simp [det,profileMetric]

theorem profile_admissible {h : R} (hp : Positive h) : Admissible (profileMetric h) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    by_cases e : i = j
    · rw [e]
    simp [profileMetric,e,Ne.symm e]
  · intro x
    simpa [profileMetric] using pow_pos (hp x) 4
  · intro x
    simpa [minor₂,profileMetric] using pow_pos (hp x) 4
  · intro x
    rw [profile_det,map_pow]
    exact pow_pos (hp x) _

def profile {h : R} (hp : Positive h) (t : ℝ) :=
  config (profileMetric h) (constR R t) (profile_admissible hp)

theorem profile_half {h : R} (hp : Positive h) (t : ℝ) :
    region.read (profile hp t) halfDensity = h := by
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g_square (profile hp t))
  change _ = eval x (det (profileMetric h)) at e
  rw [profile_det,map_mul,map_pow] at e
  have p := g_positive (profile hp t) x
  have d : eval x (g (profile hp t)).v = eval x h ^ 2 := by
    exact (sq_eq_sq₀ p.le (sq_nonneg _)).mp (by rw [pow_two,← pow_mul]; exact e)
  rw [read_halfDensity,d,Real.sqrt_sq (hp x).le]

/-- One constant scalar at which the effective potential is nonzero. -/
structure Reference (v : Interaction) where
  t : ℝ
  amplitude : ℝ
  nonzero : amplitude ≠ 0
  value : ∀ z, phi z = constR R t → region.read z v.val = constR R amplitude

def quarticRef (m c₄ Λ : ℝ) (hΛ : Λ ≠ 0) : Reference (effective (.quartic m c₄) Λ) where
  t := 0
  amplitude := 2*Λ
  nonzero := mul_ne_zero (by norm_num) hΛ
  value z hz := by
    simp [effective,Interaction.plus,Interaction.const,Interaction.quartic,Interaction.product,
      Interaction.variableField,read_scalar,hz,constR]

variable {v : Interaction} (r : Reference v)
include r

theorem generator_profile {h : R} (hp : Positive h) (f : R) :
    region.calculus.value (profile hp r.t) (generator v f) = r.amplitude * avg (f*h) := by
  change avg (region.read _ _) = _
  rw [generator,smearedHalf,map_mul (region.read _),map_mul (region.read _),
    Region.read_const,profile_half,r.value _ rfl,mul_comm _ (constR R _)]
  change avg (algebraMap ℝ R r.amplitude * (f*h)) = _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

#print axioms profile_admissible
#print axioms profile_half
#print axioms quarticRef
#print axioms generator_profile
end ADM.Quantum.Half
