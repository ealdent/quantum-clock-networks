import ModularTime.GowFull
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
variable {u v C : ℝ} {p w : ℕ → ℝ}

def bit (p : ℝ) := exp (-1/p)
def gain (p w : ℝ) := exp (-1/w)*dslope exp 0 (-1/p- -1/w)/(p*w)

theorem gain_mul {x y : ℝ} (i : 0 < x) (j : 0 < y) :
    gain x y*(x-y)=bit x-bit y := by
  have e := sub_smul_dslope exp 0 (-1/x- -1/y)
  rw [smul_eq_mul,sub_zero,exp_zero] at e
  calc
    _ = exp (-1/y)*((-1/x- -1/y)*dslope exp 0 (-1/x- -1/y)) := by
      unfold gain
      field_simp
      ring
    _ = _ := by rw [e,mul_sub,← exp_add,show -1/y+(-1/x- -1/y) = -1/x by ring,mul_one]; rfl

theorem gain_limit (a : Tendsto p atTop (𝓝 1)) (b : Tendsto w atTop (𝓝 1)) :
    Tendsto (fun n => gain (p n) (w n)) atTop (𝓝 (exp (-1))) := by
  have h := (tendsto_const_nhds (x := (-1:ℝ))).div a one_ne_zero
  have j := (tendsto_const_nhds (x := (-1:ℝ))).div b one_ne_zero
  have d := h.sub j
  rw [sub_self] at d
  have z : ContinuousAt (dslope exp 0) 0 :=
    continuousAt_dslope_same.mpr (differentiableAt_exp)
  have k := (j.rexp.mul (z.tendsto.comp d)).div (a.mul b) (by norm_num)
  simpa only [gain,Function.comp_def,dslope_same,Real.deriv_exp,exp_zero,div_one,mul_one] using k

theorem bit_limit (a : Spectrum s t p) (b : Spectrum u v w)
    (e : Tendsto (fun n => (p n-w n)/(tick n)^6) atTop (𝓝 C)) :
    Tendsto (fun n => (bit (p n)-bit (w n))/(tick n)^6) atTop (𝓝 (exp (-1)*C)) := by
  apply ((gain_limit a.flat b.flat).mul e).congr'
  filter_upwards [a.flat.eventually (lt_mem_nhds zero_lt_one),
    b.flat.eventually (lt_mem_nhds zero_lt_one)] with n i j
  rw [← mul_div_assoc,gain_mul i j]

theorem bit_identifies (a : Spectrum s t p) (b : Spectrum u v w)
    (e : Indistinguishable (bit ∘ p) (bit ∘ w)) :
    (s=u ∧ t=v) ∨ (s=t ∧ u=v) := by
  apply passive a b
  unfold Indistinguishable at e ⊢
  have m := gain_limit a.flat b.flat
  have h := e.div m (exp_pos _).ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [a.flat.eventually (lt_mem_nhds zero_lt_one),
    b.flat.eventually (lt_mem_nhds zero_lt_one),
    m.eventually (lt_mem_nhds (exp_pos _))] with n i j k
  simp only [Pi.div_apply,Function.comp_apply,← gain_mul i j]
  change 0 < gain (p n) (w n) at k
  field_simp
end ModularTime.Gowdy

