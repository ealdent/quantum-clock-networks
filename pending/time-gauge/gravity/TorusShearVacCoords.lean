import TorusShearVacRead

/-! # The two real shear coordinates along a single creation label -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l : Label ι} {o : Phase ι} {f h : Phase ι → ℂ} {t : ℂ}

variable {v u d e : ℂ}

private theorem raw_const (l : Label ι) (o : Phase ι) (v : ℂ) (n : ℕ) :
    raw l o (fun _ => v) (n+1) = 0 := by
  induction n generalizing v with
  | zero => simp [raw_step,Bargmann.D]
  | succ n ih =>
    rw [raw_step,show Bargmann.D l (fun _ => v) = (fun _ => 0) by funext z; simp [Bargmann.D]]
    exact ih 0

theorem reads_const (l : Label ι) (o : Phase ι) (t v : ℂ) :
    Reads l o t (fun _ => v) v 0 := by
  have hc (n : ℕ) : coef l o t (fun _ => v) n = if n = 0 then v else 0 := by
    cases n <;> simp [coef,raw_const]
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,(hasSum_ite_eq 0 v).congr_fun hc,?_⟩
  apply hasSum_zero.congr_fun
  intro n
  rw [hc]
  cases n <;> simp

def coord (i : ι) : Phase ι →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℂ))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem coord_apply (i : ι) (z : Phase ι) : coord i z = z.2 i := rfl

def realX (i : ι) : Phase ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (coord i))

def imagY (i : ι) : Phase ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp (coord i))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem realX_apply (i : ι) (z : Phase ι) : realX i z = ↑(z.2 i).re := rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem imagY_apply (i : ι) (z : Phase ι) : imagY i z = ↑(z.2 i).im := rfl

theorem D_realX (i : ι) : Bargmann.D (i,true) (realX i) = (fun _ => 1/2) := by
  funext z
  rw [Bargmann.D,(realX i).hasFDerivAt.fderiv]
  simp

theorem D_imagY (i : ι) : Bargmann.D (i,true) (imagY i) = (fun _ => Complex.I/2) := by
  funext z
  rw [Bargmann.D,(imagY i).hasFDerivAt.fderiv]
  simp

theorem D_coord (i : ι) : Bargmann.D (i,true) (coord i) = (fun _ => 0) := by
  funext z
  rw [Bargmann.D,(coord i).hasFDerivAt.fderiv]
  simp

theorem reads_linear (l : Label ι) (o : Phase ι) (t : ℂ)
    (a : Phase ι →L[ℝ] ℂ) (ha : a o = 0) (h : Bargmann.D l a = (fun _ => v)) :
    Reads l o t a (v*t) (v*t) := by
  have hc (n : ℕ) : coef l o t a n = if n = 1 then v*t else 0 := by
    match n with
    | 0 => simp [coef,ha]
    | 1 => rw [coef,raw_step,h]; simp
    | n+2 => rw [coef,raw_step,h,raw_const]; simp
  refine ⟨Eventually.of_forall fun _ => a.contDiff.contDiffAt,(hasSum_ite_eq 1 (v*t)).congr_fun hc,?_⟩
  apply (hasSum_ite_eq 1 (v*t)).congr_fun
  intro n
  rw [hc]
  by_cases h : n = 1 <;> simp [h]

theorem reads_realX (i : ι) (r : ℝ) (t : ℂ) :
    Reads (i,true) (origin r) t (realX i) (1/2*t) (1/2*t) :=
  reads_linear _ _ _ _ (by simp [origin]) (D_realX i)

theorem reads_imagY (i : ι) (r : ℝ) (t : ℂ) :
    Reads (i,true) (origin r) t (imagY i) (Complex.I/2*t) (Complex.I/2*t) :=
  reads_linear _ _ _ _ (by simp [origin]) (D_imagY i)

#print axioms reads_const
#print axioms reads_realX
#print axioms reads_imagY

end ADM.Quantum.TorusShearVac
