import Frontiers.path_capacity.extensions.SelectionLimit

/-! An equal endpoint pair meets the full operator criterion when its two-frequency test passes. Compression to active energies also covers a vanishing population. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {x q : ℝ}

/-- Only two dates, with equal prior. -/
theorem halves (x : ℝ) : phase balanced (2*x) = (cos x:ℂ)*wave x := by
  rw [phase,Clock.endpoint_average]
  simp only [start,finish,mul_zero,mul_one,two_mul,wave_add]
  have e : wave x + star (wave x) = 2*(cos x:ℂ) := by
    rw [Complex.star_def,Complex.add_conj,wave_re,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show wave 0 = 1 by simp [wave]]
  linear_combination (wave x/2) * e - (1/2) * phase_unit x

def frame (C : Clock 2) : CMat (Fin 2) :=
  Matrix.of fun i j => phase balanced (C.energy j-C.energy i)

theorem subframe (C : Clock 2) (p : 0 ≤ q) (k : (1 - q • frame C).PosSemidef) :
    possibleAt C balanced q := by
  choose r h _ using C.represents
  have i : Function.Injective r := by
    intro a b e
    exact Subtype.ext ((h a).symm.trans ((congrArg _ e).trans (h b)))
  apply filter_iff.mpr
  refine ⟨p,?_⟩
  have m : (1 - q • frame C).submatrix r r = 1 - q • screen C balanced Set.univ := by
    ext a b
    simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      i.eq_iff,frame,Matrix.of_apply,h,cell]
  have z := k.submatrix r
  rw [m] at z
  exact z

theorem decompose (C : Clock 2) (e : C.energy 1-C.energy 0 = 2*x) (q : ℝ) :
    let w := Axis.ket (-star (wave x))
    (1 - q • frame C) = (1 - q*(1+cos x)) • (1 : CMat (Fin 2)) +
      (q*cos x) • vecMulVec w (star w) := by
  intro w
  have l : phase balanced (C.energy 0-C.energy 1) = (cos x:ℂ) * star (wave x) := by
    rw [← neg_sub,e,show -(2*x) = 2*(-x) by ring,halves,cos_neg,wave_neg]
  have u : starRingEnd ℂ (wave x)*wave x = 1 := phase_unit x
  have t : phase balanced 0 = 1 := by simp [phase,wave]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,Complex.real_smul,e,l,t,halves,w,Axis.ket,u] <;> ring

theorem prepare (C : Clock 2) (e : C.energy 1-C.energy 0 = 2*x) (p : 0 ≤ q)
    (h : 0 ≤ x) (v : x ≤ π/2) (k : q*(1+cos x) ≤ 1) : possibleAt C balanced q := by
  apply subframe C p
  rw [decompose C e q]
  exact (PosSemidef.one.smul (sub_nonneg.mpr k)).add
    ((posSemidef_vecMulVec_self_star _).smul (mul_nonneg p
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],v⟩)))

end
end ChosenDate
