import YamabeFlat
import ShapeDilation

/-! Periodic coordinate stretches with a common prescribed local germ.
Each one-dimensional Jacobian factor has spatial mean one. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (dilation dilation_deriv)

namespace Stretch

def factor (s : ℝ) (i : I) := 1 + s • chart.d i (dilation 0 i)

theorem transverse (j i : I) (h : j ≠ i) : chart.d j (dilation 0 i) = 0 := by
  apply eval_ext
  intro x
  have e : (fun t : ℝ => eval (x+t • axis j) (dilation 0 i)) = fun _ => eval x (dilation 0 i) := by
    funext t
    have hxi : (x+t • axis j) i = x i := by
      simp only [Pi.add_apply,Pi.smul_apply,axis,if_neg h,smul_eq_mul,mul_zero,add_zero]
    exact congrArg (fun u : ℝ => eval (fun _ => u) (dilation 0 i)) hxi
  have hd := hasDerivAt_axis j (dilation 0 i) x 0
  rw [e,zero_smul,add_zero] at hd
  rw [map_zero]
  exact hd.unique (hasDerivAt_const _ _)

theorem off_axis (s : ℝ) {i j : I} (h : j ≠ i) : chart.d j (factor s i) = 0 := by
  have e (f : R) : chart.d j (s • f) = s • chart.d j f := (chart.d j).toLinearMap.map_smul _ _
  rw [factor,map_add,Derivation.map_one_eq_zero,e,chart.commute,transverse j i h,
    map_zero,smul_zero,zero_add]

theorem local_factor (s : ℝ) (i : I) :
    ∀ᶠ y in 𝓝 (0:Point), eval y (factor s i) = 1+s := by
  filter_upwards [dilation_deriv 0 i i] with y hy
  rw [factor,map_add,map_one,map_smul,smul_eq_mul,hy,if_pos rfl,mul_one]

theorem small : ∃ s : ℝ, 0 < s ∧ ∀ i, Positive (factor s i) := by
  have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, Positive (factor s i) := by
    apply eventually_all.mpr
    intro i
    exact (Variation.line 1 (chart.d i (dilation 0 i))).positive
      (by rw [zero_smul,add_zero]; exact pos_one)
  have k : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ ∀ i, Positive (factor s i) :=
    (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds)
  exact k.exists

theorem remove (s : ℝ) (i : I) (u : R) (h : chart.d i u = 0) :
    avg (factor s i * u) = avg u := by
  have e : chart.d i (dilation 0 i * u) = chart.d i (dilation 0 i) * u := by
    rw [Derivation.leibniz,h,smul_zero,zero_add,smul_eq_mul,mul_comm]
  rw [factor,add_mul,one_mul,smul_mul_assoc,← e,map_add,map_smul,stokes,smul_zero,add_zero]

theorem product_mean (s : ℝ) : avg (factor s 0 * (factor s 1 * factor s 2)) = 1 := by
  have h : chart.d 0 (factor s 1 * factor s 2) = 0 := by
    rw [Derivation.leibniz,off_axis s (by decide : (0:I) ≠ 2),
      off_axis s (by decide : (0:I) ≠ 1),smul_zero,smul_zero,add_zero]
  rw [remove s 0 _ h,remove s 1 _ (off_axis s (by decide)),factor,map_add,avg_one,
    map_smul,stokes,smul_zero,add_zero]

#print axioms small
#print axioms local_factor
#print axioms product_mean
end Stretch
end ADM.Quantum.Yamabe
