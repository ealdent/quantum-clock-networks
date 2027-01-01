import TorusShearVacConstraint
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # The one-label Bargmann jet and its Cauchy product -/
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

def Smooth (f : Phase ι → ℂ) (o : Phase ι) : Prop :=
  ∀ᶠ z in 𝓝 o, ContDiffAt ℝ ∞ f z

omit [DecidableEq ι] in
theorem Smooth.at_point (hf : Smooth f o) : ContDiffAt ℝ ∞ f o := hf.self_of_nhds

omit [DecidableEq ι] in
theorem Smooth.mul (hf : Smooth f o) (hh : Smooth h o) : Smooth (fun z => f z * h z) o :=
  (hf.and hh).mono fun _ p => p.1.mul p.2

omit [DecidableEq ι] in
theorem Smooth.add (hf : Smooth f o) (hh : Smooth h o) : Smooth (fun z => f z + h z) o :=
  (hf.and hh).mono fun _ p => p.1.add p.2

theorem Smooth.step (hf : Smooth f o) (l : Label ι) : Smooth (Bargmann.D l f) o :=
  hf.mono fun _ p => D_smooth l p

theorem D_mul (l : Label ι) (hf : DifferentiableAt ℝ f o) (hh : DifferentiableAt ℝ h o) :
    Bargmann.D l (fun z => f z * h z) o = f o * Bargmann.D l h o + Bargmann.D l f o * h o := by
  rw [Bargmann.D,fderiv_fun_mul hf hh]
  simp only [Bargmann.D,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

def raw (l : Label ι) (o : Phase ι) (f : Phase ι → ℂ) (n : ℕ) :=
  jet (List.replicate n l) f o

@[simp] theorem raw_zero (l : Label ι) (o : Phase ι) (f : Phase ι → ℂ) :
    raw l o f 0 = f o := rfl

theorem raw_step (l : Label ι) (o : Phase ι) (f : Phase ι → ℂ) (n : ℕ) :
    raw l o f (n+1) = raw l o (Bargmann.D l f) n := by
  rw [raw,raw,List.replicate_succ',jet_append]
  rfl

theorem raw_mul (l : Label ι) (hf : Smooth f o) (hh : Smooth h o) (n : ℕ) :
    raw l o (fun z => f z * h z) n =
      ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : ℂ) * (raw l o f ij.1 * raw l o h ij.2) := by
  induction n generalizing f h with
  | zero => simp
  | succ n ih =>
    have he : Bargmann.D l (fun z => f z * h z) =ᶠ[𝓝 o] fun z => f z * Bargmann.D l h z + Bargmann.D l f z * h z :=
      (hf.and hh).mono fun _ p => D_mul l (p.1.differentiableAt (by simp))
        (p.2.differentiableAt (by simp))
    rw [raw_step,raw,jet_congr_at _ he,
      jet_add _ (hf.mul (hh.step l)).at_point ((hf.step l).mul hh).at_point,
      Finset.sum_antidiagonal_choose_succ_mul (fun i j => raw l o f i * raw l o h j)]
    change raw l o (fun z => f z * Bargmann.D l h z) n + raw l o (fun z => Bargmann.D l f z * h z) n = _
    rw [ih hf (hh.step l),ih (hf.step l) hh]
    simp only [raw_step]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun a ha => by
      rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp ha).symm])

def coef (l : Label ι) (o : Phase ι) (t : ℂ) (f : Phase ι → ℂ) (n : ℕ) :=
  raw l o f n * t^n / (n.factorial : ℂ)

private theorem binomial (u v t : ℂ) {n i j : ℕ} (he : i+j=n) :
    n.choose i * (u*v) * t^n / n.factorial =
      (u * t^i / i.factorial) * (v * t^j / j.factorial) := by
  subst n
  have hv : (((i+j).choose i : ℂ) * i.factorial * j.factorial) = ((i+j).factorial : ℂ) := by
    rw [Nat.choose_symm_of_eq_add (rfl : i+j=i+j)]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have ha : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero i)
  have hb : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
  have hc : ((i+j).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  rw [pow_add]
  field_simp
  rw [← hv]
  ring

theorem coef_mul (l : Label ι) (t : ℂ) (hf : Smooth f o) (hh : Smooth h o) (n : ℕ) :
    coef l o t (fun z => f z * h z) n =
      ∑ ij ∈ Finset.antidiagonal n, coef l o t f ij.1 * coef l o t h ij.2 := by
  rw [coef,raw_mul l hf hh,Finset.sum_mul,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ ha => binomial _ _ _ (Finset.mem_antidiagonal.mp ha)

#print axioms raw_mul
#print axioms coef_mul

end ADM.Quantum.TorusShearVac
