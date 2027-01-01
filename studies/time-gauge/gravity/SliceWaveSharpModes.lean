import SliceWaveSharpCorrelation
import ConeUnique
import ConeFrontBounds
/-! # Finite massive wave trains in one coordinate -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open ADM.Cone ADM.Cone.KG
variable {δ μ₀ : ℝ}

def lineFreq (μ₀ : ℝ) (n : ℤ) := Real.sqrt (μ₀ + (n:ℝ)^2)

def waveTime (w t : ℝ) := Real.sin (w*t) / w

def mode (w : ℝ) (n : ℤ) (a : ℂ) (p : ℝ × ℝ) : ℂ :=
  (waveTime w p.1 : ℂ) * (phase (n*p.2)*a)

theorem lineFreq_pos (hμ : 0 < μ₀) (n : ℤ) : 0 < lineFreq μ₀ n :=
  Real.sqrt_pos.mpr (by positivity)

@[local fun_prop] private theorem cast_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n Complex.ofReal := Complex.ofRealCLM.contDiff

theorem mode_c2 (w : ℝ) (n : ℤ) (a : ℂ) : ContDiff ℝ 2 (mode w n a) := by
  unfold mode waveTime phase
  fun_prop

theorem mode_dt {w : ℝ} (hw : 0 < w) (n : ℤ) (a : ℂ) :
    dt (mode w n a) = fun p => (Real.cos (w*p.1) : ℂ) * (phase (n*p.2)*a) := by
  funext p
  have h := ((Real.hasDerivAt_sin (w*p.1)).comp p.1 ((hasDerivAt_id' p.1).const_mul w)).div_const w
  simp only [mul_one,mul_div_cancel_right₀ _ hw.ne'] at h
  exact (h.ofReal_comp.mul_const (phase (n*p.2)*a)).deriv

theorem mode_dtt {w : ℝ} (hw : 0 < w) (n : ℤ) (a : ℂ) (p : ℝ × ℝ) :
    dt (dt (mode w n a)) p = -(w:ℂ)^2 * mode w n a p := by
  rw [mode_dt hw]
  have h := (Real.hasDerivAt_cos (w*p.1)).comp p.1 ((hasDerivAt_id' p.1).const_mul w)
  refine (h.ofReal_comp.mul_const (phase (n*p.2)*a)).deriv.trans ?_
  simp only [mode,waveTime,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,mul_one]
  have hn : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp

theorem phase_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => phase (n*y)) (phase (n*x) * (n*Complex.I)) x := by
  have h := (((hasDerivAt_id' x).const_mul (n:ℝ)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [mul_one,Complex.ofReal_intCast] using h

theorem mode_dx (w : ℝ) (n : ℤ) (a : ℂ) :
    dx (mode w n a) = fun p => (waveTime w p.1 : ℂ) * (phase (n*p.2)*(n*Complex.I)*a) := by
  funext p
  exact (((phase_deriv n p.2).mul_const a).const_mul (waveTime w p.1 : ℂ)).deriv

theorem mode_dxx (w : ℝ) (n : ℤ) (a : ℂ) (p : ℝ × ℝ) :
    dx (dx (mode w n a)) p = -(n:ℂ)^2 * mode w n a p := by
  rw [mode_dx]
  refine ((((phase_deriv n p.2).mul_const (n*Complex.I)).mul_const a).const_mul
    (waveTime w p.1 : ℂ)).deriv.trans ?_
  unfold mode
  linear_combination (waveTime w p.1 : ℂ) * phase (n*p.2) * n^2 * a * Complex.I_sq

theorem mode_wave (hμ : 0 < μ₀) (n : ℤ) (a : ℂ) (p : ℝ × ℝ) :
    let f := mode (lineFreq μ₀ n) n a
    dt (dt f) p = (1:ℂ)^2 * dx (dx f) p - (μ₀:ℂ) * f p := by
  dsimp only
  rw [mode_dtt (lineFreq_pos hμ n),mode_dxx,
    ← Complex.ofReal_pow,lineFreq,Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem finite_wave (hμ : 0 < μ₀) (a : ℤ → ℂ) (S : Finset ℤ) :
    (fun p => ∑ n ∈ S, mode (lineFreq μ₀ n) n (a n) p) =
      evolution 1 (fun _ => μ₀) 0 (fun x => ∑ n ∈ S, phase (n*x) * a n) := by
  let f (n : ℤ) := mode (lineFreq μ₀ n) n (a n)
  have ht (p : ℝ × ℝ) : dt (fun z => ∑ n ∈ S, f n z) p = ∑ n ∈ S, dt (f n) p :=
    (HasDerivAt.fun_sum (u:=S) (fun n _ => has_dt (mode_c2 _ n (a n)) p.1 p.2)).deriv
  have hx (p : ℝ × ℝ) : dx (fun z => ∑ n ∈ S, f n z) p = ∑ n ∈ S, dx (f n) p :=
    (HasDerivAt.fun_sum (u:=S) (fun n _ => has_dx (mode_c2 _ n (a n)) p.1 p.2)).deriv
  have h₁ (p : ℝ × ℝ) : dt (dt (fun z => ∑ n ∈ S, f n z)) p =
      ∑ n ∈ S, dt (dt (f n)) p := by
    rw [funext ht]
    exact (HasDerivAt.fun_sum (u:=S) (fun n _ => has_dtt
      (mode_c2 (lineFreq μ₀ n) n (a n)) p.1 p.2)).deriv
  have h₂ (p : ℝ × ℝ) : dx (dx (fun z => ∑ n ∈ S, f n z)) p =
      ∑ n ∈ S, dx (dx (f n)) p := by
    rw [funext hx]
    exact (HasDerivAt.fun_sum (u:=S) (fun n _ => has_dxx
      (mode_c2 (lineFreq μ₀ n) n (a n)) p.1 p.2)).deriv
  refine evolution_unique one_ne_zero contDiff_const contDiff_const
    (ContDiff.sum (fun n _ => by unfold phase; fun_prop))
    (ContDiff.sum (fun n _ => mode_c2 _ n _)) ?_ ?_ ?_
  · intro p
    rw [h₁,h₂,Complex.ofReal_one,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => mode_wave hμ n (a n) p
  · intro x
    simp [mode,waveTime]
  · intro x
    rw [ht]
    exact Finset.sum_congr rfl fun n _ => by
      unfold f
      rw [mode_dt (lineFreq_pos hμ _)]
      simp

#print axioms mode_wave
#print axioms finite_wave
end ADM.Slice.WaveSharp
