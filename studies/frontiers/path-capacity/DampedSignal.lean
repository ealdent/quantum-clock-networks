import Frontiers.path_capacity.extensions.MixedPartner

/-! A damped equatorial qubit. Its initial population average is exactly the fixed dephased target used in the pure theorem. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

/-- Balanced energy populations, tunable off-diagonal amplitude a/2. -/
def signal (x a : ℝ) (l : 0 ≤ a) (v : a ≤ 1) : Orbit (fast x) where
  init := ((1-a)/2) • (1 : CMat (Fin 2)) +
    (a/2) • vecMulVec (fun _ => 1) (star (fun _ => 1))
  ps := (PosSemidef.one.smul (by linarith : 0 ≤ (1-a)/2)).add
    ((posSemidef_vecMulVec_self_star _).smul (by positivity : 0 ≤ a/2))
  diag i := by
    simp [vecMulVec_apply,fast,Complex.real_smul]
    ring

variable {a x L q : ℝ} (l : 0 ≤ a) (v : a ≤ 1)
theorem off (x : ℝ) : (signal x a l v).init 0 1 = (↑(a/2):ℂ) := by
  simp [signal,vecMulVec_apply,Complex.real_smul]

theorem size (x : ℝ) : radius (signal x a l v) = a := by
  rw [radius,off,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a/2)]
  ring

theorem rotation (h : 0 < x) : frequency (fast x) = x := by
  have y : ((fast x).energy 0 - (fast x).energy 1)/2 = -x := by simp [fast];ring
  rw [frequency,y,abs_neg,abs_of_pos h]

theorem score_pair (x : ℝ) :
    let R := signal x a l v
    score (R.avg (Measure.dirac start)) (R.avg (Measure.dirac finish))
      (Axis.yes x) (Axis.no x) = 1/2 + a/2*sin x := by
  intro R
  rw [Axis.read_score x (R.normalized _) (R.normalized _) (R.positive _).1 (R.positive _).1,
    R.point,R.point,R.cell,R.cell]
  have u : R.init 0 1 = (↑(a/2):ℂ) := off l v x
  have w : (fast x).energy 0 - (fast x).energy 1 = -2*x := by simp [fast]
  simp only [u,start,finish,mul_zero,mul_one,show wave 0 = 1 by simp [wave],w]
  rw [Axis.response]

theorem marginal (h : 0 < x) :
    marginalState (fast x) = (1/2:ℝ) • (1 : CMat (Fin 2)) := by
  let C := fast x
  have a (i : Fin 2) : 0 < C.p i := by simp [C,fast]
  have e : Function.Injective C.energy := by
    intro i j u
    fin_cases i <;> fin_cases j <;> first | rfl | simp [C,fast,h.ne'] at u
  rw [← fixed]
  ext i j
  rw [formula C i j 1 (a i) (a j),Matrix.smul_apply,Matrix.one_apply,Matrix.one_apply]
  by_cases b : i=j
  · subst j
    simp only [ite_true,Complex.real_smul,mul_one,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (a i).le]
    rfl
  have n : (⟨C.energy j,C.occupied (a j)⟩ : C.active) ≠ ⟨C.energy i,C.occupied (a i)⟩ :=
    fun z => b (e (congrArg Subtype.val z.symm))
  rw [if_neg n,if_neg b,mul_zero,smul_zero]

end
end MixedDate
