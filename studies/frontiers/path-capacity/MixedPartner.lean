import Frontiers.path_capacity.extensions.MixedDecision

/-! An explicit partner-only POVM on one Bell pair. Every reported event has the desired unnormalized state, including distributions with a continuous part. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

def line (ia : Fin 2 × Fin 2) : ℂ := if ia.1 = ia.2 then 1 else 0

/-- A stationary pair with complementary energies and maximally mixed marginals. -/
def bell (C : Clock 2) : Joint C (Fin 2) where
  energy i := -C.energy i
  state := (1/2:ℝ) • vecMulVec line (star line)
  pos := (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2)
  tr := by
    norm_num [trace,Fintype.sum_prod_type,Fin.sum_univ_two,vecMulVec_apply,line,Complex.real_smul]
  steady i j a b n := by
    by_cases h : i=a
    · have f : j ≠ b := by intro e;apply n;rw [h,e];ring
      simp [vecMulVec_apply,line,f]
    simp [vecMulVec_apply,line,h]

theorem bell_read (C : Clock 2) (F : CMat (Fin 2)) :
    read (bell C).state F = (1/2:ℝ) • Fᵀ := by
  ext i j
  simp [bell,RemoteTime.read,vecMulVec_apply,line,Complex.real_smul]

variable (R : Orbit C) (τ : Measure Interval) [IsProbabilityMeasure τ] (q : ℝ)

def detector (p : 0 ≤ q) (k : (1 - (2*q) • R.avg τ).PosSemidef) : FilterReader (Fin 2) where
  E s := (2*q) • (weight τ R.state s)ᵀ
  pos s _ := (integral_ps τ _ s R.path.regular R.path.ps).transpose.smul (by positivity)
  fail := by
    have u := k.transpose
    rw [transpose_sub,transpose_one,transpose_smul] at u
    simpa only [weight,Measure.restrict_univ,Orbit.avg,Source.average,Orbit.path] using u
  sigma B h t a b := by
    simp only [Matrix.smul_apply,transpose_apply]
    exact (additive τ _ R.path.regular B h t b a).const_smul (2*q)

theorem from_bell (p : 0 ≤ q) (k : (1 - (2*q) • R.avg τ).PosSemidef) :
    delivers R τ q ((1/2:ℝ) • (1:CMat (Fin 2))) := by
  refine ⟨p,Fin 2,inferInstance,inferInstance,bell C,detector R τ q p k,?_,?_⟩
  · rw [bell_read,transpose_one]
  intro s _
  rw [bell_read]
  simp only [detector,transpose_smul,transpose_transpose,smul_smul]
  rw [show (1/2:ℝ)*(2*q) = q by ring]

end
end MixedDate
