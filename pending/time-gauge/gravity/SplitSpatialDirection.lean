import SplitSpatialMatrix

/-! # The spatial generator on a pure creation direction -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def shiftData (X : Vec R) : ClassicalData Frequency Slot :=
  fun T z => (avg (val (config T z) (shift X)) : ℂ)

def Represents (X : Vec R) {T : Finset Frequency} (P : Input T) : Prop :=
  ∀ z : RealFields T, realValue z P = shiftData X T z

variable {X : Vec R} {T : Finset Frequency} {P : Input T}

theorem project_smul (c : ℝ) (q : Tensor R) : project (c • q) = c • project q := by
  funext i j
  simp only [project_at,Pi.smul_apply,←smul_add,mul_smul_comm]

theorem shift_degree (X : Vec R) : Degree (shift X) 2 := by
  intro x c
  rw [val_shift,val_shift,metric,metric,momentum,momentum]
  have hr (b : Bool) : raw (c • x) b = c • raw x b := rfl
  rw [hr,hr,project_smul,project_smul]
  have hl (q : Tensor R) : lie chart X (c • q) = c • lie chart X q := by
    funext i j
    simp only [lie,Pi.smul_apply,Derivation.map_smul,mul_smul_comm,smul_mul_assoc,smul_add,
      Finset.smul_sum]
  rw [hl]
  simp only [pair,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum,pow_two]

theorem Represents.degree (hp : Represents X P) : Quadratic P := by
  apply real_ext
  intro z
  have he : realValue z (dilate P) = realValue ((2:ℝ) • z) P := by
    simp [realValue,eval_dilate]
  have hs : realValue z ((4:ℂ) • P) = 4 * realValue z P := by
    change MvPolynomial.aeval (R:=ℂ) (fun a => (z a:ℂ)) ((4:ℂ) • P) = _
    rw [map_smul,smul_eq_mul]
    rfl
  rw [he,hs,hp,hp,shiftData,shiftData,config_smul,shift_degree X _ 2,map_smul,smul_eq_mul]
  push_cast
  ring

abbrev Amplitude := Slot → ℝ

def polarized (A : Amplitude) (u : R) : Tensor R := project (fun i j => A (i,j) • u)

def response (X : Vec R) (A : Amplitude) (u : R) : ℝ :=
  avg (pair (polarized A u) (lie chart X (polarized A u)))

def field (T : Finset Frequency) (A : Amplitude) (h : Coeff) (r : ℝ) : RealFields T :=
  fun a => (if a.2.2 then r else 1) * (A a.2.1 * h a.1)

variable {h : Coeff}

theorem field_read (ht : h.support ⊆ T) (A : Amplitude) (r : ℝ) (b : Bool) :
    project (raw (config T (field T A h r)) b) =
      (if b then r else 1) • polarized A (packet h) := by
  rw [polarized,←project_smul]
  congr 1
  funext i j
  simp only [raw,config,field,Pi.smul_apply,←packet_on ht,Finset.smul_sum,smul_smul]

theorem real_response (hp : Represents X P) (ht : h.support ⊆ T) (A : Amplitude) (r : ℝ) :
    realValue (field T A h r) P = r * (response X A (packet h) : ℂ) := by
  rw [hp,shiftData,val_shift,metric,momentum,field_read ht,field_read ht]
  simp only [response,Bool.false_eq_true,if_false,if_true,one_smul,pair,Pi.smul_apply,
    smul_mul_assoc,←Finset.smul_sum,map_smul,smul_eq_mul,Complex.ofReal_mul]

private def line (T : Finset Frequency) (A : Amplitude) (h : Coeff) (a : Label (↥T) Slot) :
    MvPolynomial Unit ℂ :=
  (if a.2.2 then MvPolynomial.X () else 1) * MvPolynomial.C ((A a.2.1 * h a.1:ℝ):ℂ)

private theorem line_value (A : Amplitude) (h : Coeff) (T : Finset Frequency)
    (r : ℝ) (a : Label (↥T) Slot) :
    MvPolynomial.eval (fun _ => (r:ℂ)) (line T A h a) = (field T A h r a:ℂ) := by
  simp only [line,field]
  split <;> simp

private theorem complex_response (hp : Represents X P) (ht : h.support ⊆ T) (A : Amplitude) :
    MvPolynomial.aeval (line T A h) P =
      MvPolynomial.X () * MvPolynomial.C (response X A (packet h):ℂ) := by
  apply real_ext
  intro x
  have he : (fun i => (x i:ℂ)) = fun _ => (x ():ℂ) := by funext i; cases i; rfl
  rw [realValue,realValue,he,eval_comp]
  simp only [line_value,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  exact real_response hp ht _ _

def probe (A : Amplitude) (h : Coeff) : Mode ⊕ Mode → ℂ
  | .inl (k,i) => ((A i * h k:ℝ):ℂ) / Cube.scale
  | .inr _ => 0

private theorem probe_slot (A : Amplitude) (h : Coeff) (a : Label (↥T) Slot) :
    MvPolynomial.eval (probe A h) (symbol Cube.scale ((a.1:Frequency),a.2)) =
      MvPolynomial.eval (fun _ => Complex.I) (line T A h a) := by
  have hs : (Cube.scale:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/2)).ne'
  rcases a with ⟨k,i,(_|_)⟩ <;>
    simp [symbol,probe,mode,raiseCoeff,lowerCoeff,line,MvPolynomial.smul_eq_C_mul] <;>
    field_simp

theorem creation_response (hp : Represents X P) (ht : h.support ⊆ T) (A : Amplitude) :
    MvPolynomial.eval (probe A h) (substitute Cube.scale T P) =
      Complex.I * (response X A (packet h) : ℂ) := by
  rw [substitute,eval_comp]
  have he := congrArg (MvPolynomial.eval (fun _ => Complex.I)) (complex_response hp ht A)
  simp only [eval_comp,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X] at he
  simp only [probe_slot]
  exact he

#print axioms project_smul
#print axioms shift_degree
#print axioms Represents.degree
#print axioms field_read
#print axioms real_response
#print axioms creation_response
end ADM.SplitWick.Domain.Spatial
