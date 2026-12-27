import Frontiers.time_gauge.extensions.Gain

/-! Rank-one tests attain every phase of the largest possible gain. -/
namespace SizeTest
open Complex Matrix SizeRead
open scoped ComplexOrder
noncomputable section

def beam (v : ℂ) : Joint := (2⁻¹:ℂ) • (arms + kick ((Real.sqrt 2:ℂ)*v))
def sharpTest (v : ℂ) : Test := vecMulVec (beam v) (star (beam v))

theorem unit_beam {v : ℂ} (h : ‖v‖ = 1) : star (beam v) ⬝ᵥ beam v = 1 := by
  rw [beam,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,test_mass,
    norm_mul,h,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),← ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem beam_sector (v : ℂ) (i : Pair) (h : sector i ≠ 2) : beam v i = 0 := by
  have a : i ≠ hi := fun e => h (by rw [e];rfl)
  have b : i ≠ back := fun e => h (by rw [e];rfl)
  have c : i ≠ mid := fun e => h (by rw [e];rfl)
  simp [beam,arms,kick,a,b,c]

theorem projector {v : ℂ} (n : ‖v‖ = 1) :
    (sharpTest v)ᴴ = sharpTest v ∧ sharpTest v * sharpTest v = sharpTest v := by
  simp [sharpTest,conjTranspose_vecMulVec,vecMulVec_mul_vecMulVec,unit_beam n]

theorem feasible {v : ℂ} (n : ‖v‖ = 1) : Allowed (sharpTest v) := by
  obtain ⟨a,b⟩ := projector n
  constructor
  · simpa only [a,b] using posSemidef_conjTranspose_mul_self (sharpTest v)
  · have t := posSemidef_conjTranspose_mul_self (1-sharpTest v)
    rw [conjTranspose_sub,conjTranspose_one,a,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,b,sub_self,sub_zero] at t
    exact t
  · intro i j h
    by_cases c : sector i = 2
    · have e : sector j ≠ 2 := fun d => h (c.trans d.symm)
      simp [sharpTest,vecMulVec_apply,beam_sector v j e]
    simp [sharpTest,vecMulVec_apply,beam_sector v i c]

theorem response (v : ℂ) : gain (sharpTest v) = ((Real.sqrt 2 / 2 : ℝ):ℂ) * v := by
  have hb : hi ≠ back := by decide
  have bm : back ≠ mid := by decide
  simp [beam,sharpTest,vecMulVec_apply,gain,arms,kick,hb,bm,hb.symm,bm.symm,apart,apart.symm]
  ring

theorem optimal {v : ℂ} (n : ‖v‖ = 1) :
    Allowed (sharpTest v) ∧ ‖gain (sharpTest v)‖ = Real.sqrt 2 / 2 ∧
    ∀ E, Allowed E → ‖gain E‖ ≤ ‖gain (sharpTest v)‖ := by
  have g : ‖gain (sharpTest v)‖ = Real.sqrt 2 / 2 := by
    rw [response,norm_mul,n,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact ⟨feasible n,g,fun _ h => (gain_le h).trans_eq g.symm⟩

end
end SizeTest
