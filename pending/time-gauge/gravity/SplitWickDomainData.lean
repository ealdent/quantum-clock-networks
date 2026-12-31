import SplitWickDomainDensity
import SplitWickDomainScale

/-! # The continuum ADM normal on the finite external wave configurations -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

abbrev Mode := Frequency × Slot
abbrev Occupation := Mode →₀ ℕ
abbrev RealFields (T : Finset Frequency) := Label (↥T) Slot → ℝ
abbrev Input (T : Finset Frequency) := MvPolynomial (Label (↥T) Slot) ℂ

def wave (k : Frequency) : R :=
  ⟨fun x => Cube.wave x k, Cube.wave_smooth k, by
    intro i x
    have he : x + (2 * Real.pi) • axis i =
        Cube.shift x (fun j => if i=j then 1 else 0) := by
      funext j
      by_cases h : i = j <;> simp [axis,Cube.shift,h]
    rw [he]
    exact Cube.wave_periodic k _ _⟩

theorem wave_eval (k : Frequency) (x : Point) :
    eval x (wave k) = Cube.wave x k := rfl

def config (T : Finset Frequency) (z : RealFields T) : Data :=
  fun a => ∑ k : T, z (k,a) • wave k

theorem config_eval (T : Finset Frequency) (z : RealFields T) (a : Slot × Bool) (x : Point) :
    eval x (config T z a) = Cube.synthesize T z a x := by
  simp [config,Cube.synthesize,wave_eval,mul_comm]

theorem config_smul (T : Finset Frequency) (z : RealFields T) (c : ℝ) :
    config T (c • z) = c • config T z := by
  funext a
  simp only [config,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

def normalData (f : R) : ClassicalData Frequency Slot :=
  fun T z => (avg (SplitADM.val (config T z) (normal f)) : ℂ)

def Represents (f : R) {T : Finset Frequency} (P : Input T) : Prop :=
  ∀ z : RealFields T, realValue z P = normalData f T z

variable {f : R} {T : Finset Frequency} {P : Input T}

private theorem real_double (z : RealFields T) (P : Input T) :
    realValue z (dilate P) = realValue ((2:ℝ) • z) P := by
  simp [realValue,eval_dilate]

theorem Represents.leading (h : Represents f P) (z : RealFields T) :
    realValue z (topTen P) = 768 * (avg (f * val (config T z) kinetic) : ℂ) := by
  have hp : realValue z (topTen P) = realValue ((2:ℝ) • z) P - 256 * realValue z P := by
    rw [←real_double]
    change MvPolynomial.aeval (R:=ℂ) (fun a => (z a:ℂ)) (topTen P) = _
    rw [topTen,map_sub,map_smul,smul_eq_mul]
    rfl
  rw [hp,h,h,normalData,normalData,config_smul]
  change (avg (f * (val ((2:ℝ) • config T z) kinetic + val ((2:ℝ) • config T z) potential)) : ℂ)
    - 256 * (avg (f * (val (config T z) kinetic + val (config T z) potential)) : ℂ) = _
  rw [Degree.motion _ 2,Degree.curvature _ 2]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  push_cast
  ring

theorem Represents.degree (h : Represents f P) : TwoDegrees P := by
  apply real_ext
  intro z
  have hp : realValue z ((1024:ℂ) • topTen P) = 1024 * realValue z (topTen P) := by
    change MvPolynomial.aeval (R:=ℂ) (fun a => (z a:ℂ)) ((1024:ℂ) • topTen P) = _
    rw [map_smul,smul_eq_mul]
    rfl
  rw [real_double,hp,h.leading,h.leading,config_smul,Degree.motion _ 2,mul_smul_comm,
    map_smul,smul_eq_mul]
  push_cast
  ring

def diagField (u : R) : Tensor R := fun i j => if i = j then u else 0

theorem diagonal_kinetic (u v : R) :
    kineticNum (diagField u) (diagField v) = (-3/2:ℝ) • (u^8 * v^2) := by
  apply eval_ext
  intro x
  simp only [kineticNum,diagField,det,pair,both,Fin.sum_univ_three,half]
  simp
  ring

#print axioms wave
#print axioms wave_eval
#print axioms config_eval
#print axioms config_smul
#print axioms Represents.leading
#print axioms Represents.degree
#print axioms diagonal_kinetic
end ADM.SplitWick.Domain
