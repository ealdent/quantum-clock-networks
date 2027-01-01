import TorusCanonicalSolo

/-! # An exact one-pair shear from two auxiliary resonances. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open Real (log sin cos)
open scoped Real

/-- Two gains at one auxiliary log-scale duration, tuned to the desired shear. -/
theorem resonance {d : ℝ} (hd : 0 < d) :
    ∃ k t : ℝ, k ≠ 0 ∧ waveAngle k t = 2*π ∧
      waveAngle (2*k) t = 2*π + 2*π ∧ d = (exp t - 1)/(2*k) := by
  let u := 2*π*d
  let v := Real.sqrt (u^2+2*u)
  let x := 1+u+v
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv₂ : v^2 = u^2+2*u := Real.sq_sqrt (by positivity)
  have hx : 1 < x := by unfold x; linarith
  have hx₀ : 0 < x := by linarith
  have hm := sub_pos.mpr hx
  let k := 2*π*x/(x-1)
  have hk : 0 < k := by unfold k; positivity
  have hh : (x-1)^2 = 2*u*x := by
    unfold x
    linear_combination hv₂
  have ha : waveAngle k (log x) = 2*π := by
    rw [waveAngle, Real.exp_neg, Real.exp_log hx₀]
    unfold k
    field_simp
  refine ⟨k,log x,hk.ne',ha,?_,?_⟩
  · rw [←ha,waveAngle,waveAngle]
    ring
  rw [Real.exp_log hx₀,eq_div_iff (by positivity)]
  unfold k
  unfold u at hh
  field_simp
  nlinarith [hh]

/-- Real symplectic matrix [exp(-t), -d; 0, exp(t)] in traveling variables. -/
def sendA (d t : ℝ) : ℂ := ((exp (-t) : ℂ)+exp t+Complex.I*d)/2
def sendB (d t : ℝ) : ℂ := ((exp (-t) : ℂ)-exp t-Complex.I*d)/2

theorem resonant_row (i : Site) {k : ℝ} (hk : k ≠ 0) (t : ℝ)
    (hs : sin (waveAngle k t) = 0) (hc : cos (waveAngle k t) = 1) :
    Row (solo i k t) i (sendA ((1-exp (-t))/k) t) (sendB ((1-exp (-t))/k) t) := by
  convert solo_row i hk t using 1
  all_goals
    simp only [sendA,sendB,alpha,beta,Pair.waveDen,Pair.waveNum,Pair.q,Pair.p,
      Pair.waveH,Pair.waveP,hs,hc,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_zero,
      Complex.ofReal_one,map_add,map_sub,map_neg,map_div₀,map_mul,Complex.conj_I,map_one,
      Complex.conj_ofReal,map_zero]
    ring_nf
    rw [Complex.I_sq]
    ring

theorem send_mul {d f t r : ℝ} (h : Row U i (sendA d t) (sendB d t))
    (k : Row V i (sendA f r) (sendB f r)) (hu : Admissible U) :
    Row (U.trans V) i (sendA (exp (-r)*d+f*exp t) (t+r))
      (sendB (exp (-r)*d+f*exp t) (t+r)) := by
  convert h.thenDo k hu using 1 <;>
    simp only [sendA,sendB,neg_add,Real.exp_add,Complex.ofReal_add,Complex.ofReal_mul,
      map_add,map_sub,map_mul,map_ofNat,map_div₀,Complex.conj_I,Complex.conj_ofReal] <;> ring

theorem send_inv {d t : ℝ} (h : Row U i (sendA d t) (sendB d t)) (hu : Admissible U) :
    Row U.symm i (sendA (-d) (-t)) (sendB (-d) (-t)) := by
  have g : sendA d t*conj (sendA d t)-sendB d t*conj (sendB d t)=1 := by
    simp only [sendA,sendB,map_add,map_sub,map_div₀,map_ofNat,map_mul,Complex.conj_ofReal,
      Complex.conj_I,map_inv₀,Real.exp_neg,Complex.ofReal_inv]
    have he := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    field_simp
    ring
  convert h.inv hu g using 1 <;>
    simp only [sendA,sendB,neg_neg,Complex.ofReal_neg,map_add,map_mul,map_ofNat,
      map_div₀,Complex.conj_I,Complex.conj_ofReal] <;> ring

#print axioms resonance
#print axioms resonant_row
#print axioms send_mul
#print axioms send_inv

end ADM.Quantum.Osgood.Quadratic.Canonical
