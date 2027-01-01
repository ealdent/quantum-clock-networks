import TensorWardAxis

/-! # An algebraic test for couplings between different axis weights -/
noncomputable section
namespace ADM.Quantum.TensorWard
open TorusSpace DensityCov
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000

def Mixed (i : Fin 3) (u v : ℝ) (B : Form) : Prop :=
  ∀ h, Axial i h → ∀ f g : R, B (ρ u i h f) g + B f (ρ v i h g) = 0

namespace Mixed
variable {i : Fin 3} {a b : R} {u v : ℝ} {B : Form}

theorem twice (H : Mixed i u v B) (ha : Axial i a) (hb : Axial i b) (f g : R) :
    B (ρ u i a (ρ u i b f)) g = B f (ρ v i b (ρ v i a g)) := by
  linear_combination H a ha (ρ u i b f) g - H b hb f (ρ v i a g)

theorem multiplier (H : Mixed i u v B) (ha : Axial i a) (hb : Axial i b) (f g : R) :
    2*u*(u-1) * B ((chart.d i a * chart.d i b) * f) g =
    2*v*(v-1) * B f ((chart.d i a * chart.d i b) * g) := by
  have e (x y : R) : B ((2*u*(u-1)) • x) y = 2*u*(u-1)*B x y := by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have d (x y : R) : B x ((2*v*(v-1)) • y) = 2*v*(v-1)*B x y := by
    rw [map_smul,smul_eq_mul]
  rw [← e,← d,← second,← second]
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  linear_combination H.twice ha hb f g + H.twice hb ha f g -
    H.twice (axial_one i) (ha.mul hb) f g - H.twice (ha.mul hb) (axial_one i) f g

/-- Summing the sine and cosine anticommutators gives the identity multiplier. -/
theorem casimir (H : Mixed i u v B) (f g : R) :
    (u-v)*(u+v-1)*B f g = 0 := by
  have hc := H.multiplier (axial_cs i) (axial_cs i) f g
  have hs := H.multiplier (axial_sn i) (axial_sn i) f g
  have hn : -sn i * -sn i = sn i * sn i := by
    apply eval_ext
    intro x
    rw [map_mul,map_neg,map_mul,neg_mul_neg]
  simp only [d_cs,d_sn,ite_true,hn] at hc hs
  have e (a : R) : sn i * sn i * a + cs i * cs i * a = a := by
    rw [← add_mul,← sq,← sq,circle,one_mul]
  have l := congrArg (fun x => B x g) (e f)
  have r := congrArg (B f) (e g)
  simp only [map_add,LinearMap.add_apply] at l r
  linear_combination (1/2)*hc + (1/2)*hs - u*(u-1)*l + v*(v-1)*r

theorem zero (H : Mixed i u v B) (hz : u ≠ 0) (hh : u ≠ 1/2) (ho : u ≠ 1)
    (hne : u+v ≠ 1) (f g : R) : B f g = 0 := by
  by_cases he : u = v
  · subst v
    exact AxisWard.zero H hz hh ho f g
  exact (mul_eq_zero.mp (H.casimir f g)).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr he) (sub_ne_zero.mpr hne))

#print axioms casimir
#print axioms zero
end Mixed
end ADM.Quantum.TensorWard
