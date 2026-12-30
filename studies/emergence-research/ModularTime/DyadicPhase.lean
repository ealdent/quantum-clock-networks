import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section

def triangle (F : ℝ → ℂ) (t : ℝ) := F t ^ 2 * conj (F (2*t))

variable {F : ℝ → ℂ} {d : ℝ}

theorem small {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ d > 0, ∀ t ∈ Icc (0:ℝ) d, P t := by
  obtain ⟨r,p,h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2,by positivity,fun t a => h ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg a.1]
  linarith [a.2]

theorem scale (hf : Continuous F) (unit : F 0 = 1)
    (hd : 0 < d) (real : ∀ t ∈ Ioc 0 d, (triangle F t).im = 0) :
    ∃ b > 0, ∀ t ∈ Icc 0 b, (F (2*t)).arg = 2*(F t).arg := by
  have p : ContinuousAt (fun t => (F t).arg) 0 :=
    (Complex.continuousAt_arg (by simp [unit])).comp hf.continuousAt
  have j : ContinuousAt (fun t => (F t).arg) (2*(0:ℝ)) := by simpa using p
  have q := j.comp (show ContinuousAt (fun t : ℝ => 2*t) 0 by fun_prop)
  have c : Continuous (triangle F) := by unfold triangle; fun_prop
  have k : ∀ᶠ t in 𝓝 (0:ℝ), t < d ∧ F t ≠ 0 ∧ F (2*t) ≠ 0 ∧ 0 < (triangle F t).re ∧
      |(F t).arg| < π/5 ∧ |(F (2*t)).arg| < π/5 := by
    apply Filter.Eventually.and (gt_mem_nhds hd)
    refine (hf.continuousAt.eventually_ne (by simp [unit])).and ?_
    refine ((show ContinuousAt (fun t : ℝ => F (2*t)) 0 by fun_prop).eventually_ne
      (by simp [unit])).and ?_
    refine (((Complex.continuous_re.comp c).continuousAt).eventually (lt_mem_nhds (by simp [triangle,unit]))).and ?_
    exact (p.abs.eventually (gt_mem_nhds (by simp [unit,pi_pos]))).and
       (q.abs.eventually (gt_mem_nhds (by simp [unit,pi_pos])))
  obtain ⟨b,u,h⟩ := small k
  refine ⟨b,u,fun t a => ?_⟩
  rcases a.1.eq_or_lt with e|e
  · rw [← e]; simp [unit]
  obtain ⟨td,y,z,f,g,j⟩ := h t a
  rw [abs_lt] at g j
  have h0 := Complex.arg_eq_zero_iff.mpr ⟨f.le,real t ⟨e,td.le⟩⟩
  have hv := Complex.arg_mul y y (by constructor <;> linarith [pi_pos])
  have hw : (conj (F (2*t))).arg = -(F (2*t)).arg := by
    rw [Complex.arg_conj,if_neg (by linarith [pi_pos])]
  unfold triangle at h0
  rw [sq,Complex.arg_mul (mul_ne_zero y y) (by simpa using z)
      (by rw [hv,hw];constructor <;> linarith [pi_pos]),hv,hw] at h0
  linarith

variable {g : ℝ → ℝ} (h : ∀ t ∈ Icc 0 d, g (2*t) = 2*g t)
include h

theorem multiples {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : 2^n*x ≤ d) :
    g (2^n*x) = 2^n*g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc] at p ⊢
    have a : 0 ≤ 2^n*x := by positivity
    have q : 2^n*x ≤ d := by linarith
    rw [h _ ⟨a,q⟩,ih q,mul_assoc]

theorem bounded (hd : 0 < d) (up : ∀ t, |g t| ≤ π)
    {x : ℝ} (hx : 0 < x) (p : x ≤ d) : |g x| ≤ 2*π/d*x := by
  obtain ⟨n,a,b⟩ := exists_nat_pow_near ((one_le_div hx).mpr p) (show (1:ℝ)<2 by norm_num)
  rw [le_div_iff₀ hx] at a
  rw [div_lt_iff₀ hx,pow_succ'] at b
  have u := up (2^n*x)
  rw [multiples h hx.le n a, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^n)] at u
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  nlinarith only [mul_le_mul_of_nonneg_right u hd.le,mul_le_mul_of_nonneg_left b.le pi_pos.le]

theorem linear {m : ℝ} (slope : Tendsto (fun t => g t/t) (𝓝[>] (0:ℝ)) (𝓝 m))
    {x : ℝ} (hx : 0 < x) (p : x ≤ d) : g x = m*x := by
  let u : ℕ → ℝ := fun n => (1/2)^n*x
  have pos (n : ℕ) : 0 < u n := by unfold u; positivity
  have z : Tendsto u atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall pos⟩
    simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)).mul_const x
  have e : ∀ n, g x/x = g (u n)/u n := by
    intro n
    have a : 2^n * u n = x := by
      unfold u
      rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]
    have b := multiples h (pos n).le n (a.trans_le p)
    rw [a] at b
    rw [div_eq_div_iff hx.ne' (pos n).ne',b]
    linear_combination g (u n) * a
  have eq : g x/x = m := tendsto_nhds_unique tendsto_const_nhds
    ((slope.comp z).congr (fun n => (e n).symm))
  exact (div_eq_iff hx.ne').mp eq

end
end ModularTime.Orientation
