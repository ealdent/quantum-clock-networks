import LapseShellFew
import LapseShellPositive

/-! # Two explicit small lists of real trigonometric lapses -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus

structure Face (d : ℕ) where
  axis : Fin d → Fin 3
  embed : Index d → Index 3
  inj : Function.Injective embed
  step : ∀ k i, embed (next k i) = next (embed k) (axis i)
  size : ∀ k, height (embed k) = height k
  primary : R
  other : Fin d → R
  product : ∀ i, primary = other i * (1+cs (axis i))
  cap : ∀ i x, |eval x (other i)| ≤ 2
  nonneg : ∀ x, 0 ≤ eval x primary
  at_zero : 0 < eval 0 primary

namespace Face

private theorem nn (i : I) (x : Point) : 0 ≤ eval x (1 + cs i) := by
  rw [map_add,map_one,cs_eval,add_comm]
  exact neg_le_iff_add_nonneg.mp (Real.neg_one_le_cos _)

private theorem bound (i : I) (x : Point) : |eval x (1 + cs i)| ≤ 2 := by
  rw [abs_of_nonneg (nn i x),map_add,map_one,cs_eval]
  linarith [Real.cos_le_one (x i)]

/-- Two lapses L=1+cos x₀ and M=sin x₀. -/
def line : Face 1 where
  axis _ := 0
  embed k := ![k 0,0,0]
  inj := by
    intro k l he
    funext i
    fin_cases i
    exact congrFun he 0
  step := by
    intro k i
    funext j
    fin_cases i
    fin_cases j <;> simp [next]
  size k := by simp [height,rank,Fin.sum_univ_succ]
  primary := 1 + cs 0
  other _ := 1
  product _ := (one_mul _).symm
  cap _ x := by rw [map_one,abs_one]; norm_num
  nonneg := nn _
  at_zero := by simp

/-- Three lapses on a coordinate plane, without any restriction on
the third coordinate of the configuration. -/
def plane : Face 2 where
  axis := ![0,1]
  embed k := ![k 0,k 1,0]
  inj := by
    intro k l he
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
  step := by
    intro k i
    funext j
    fin_cases i <;> fin_cases j <;> simp [next]
  size k := by simp [height,rank,Fin.sum_univ_succ]
  primary := (1 + cs 0)*(1 + cs 1)
  other := ![1 + cs 1,1 + cs 0]
  product i := by
    fin_cases i
    · exact mul_comm _ _
    · rfl
  cap i x := by fin_cases i <;> exact bound _ x
  nonneg x := by rw [map_mul]; exact mul_nonneg (nn _ _) (nn _ _)
  at_zero := by simp

variable {d : ℕ} (f : Face d)

def waves : Waves d R where
  c k := modes.c (f.embed k)
  s k := modes.s (f.embed k)
  C i := modes.C (f.axis i)
  S₁ i := modes.S₁ (f.axis i)
  add_c k i := by rw [f.step,modes.add_c]
  add_s k i := by rw [f.step,modes.add_s]
  sub_c k i := by rw [f.step,modes.sub_c]
  sub_s k i := by rw [f.step,modes.sub_s]
  circle k := modes.circle _

private theorem identity {A : Type} [CommRing A] (b c s p q : A)
    (he : s^2 + c^2 = 1) :
    b*s*(p + (c*p-s*q)) = b*(1+c)*((s*p+c*q)-q) ∧
    b*s*(q + (s*p+c*q)) = b*(1+c)*(p-(c*p-s*q)) := by
  constructor
  · linear_combination -(b*q) * he
  · linear_combination (b*p) * he

def pulses : Cayley d R where
  w := f.waves
  L := f.primary
  M i := f.other i * sn (f.axis i)
  cos k i := by
    have he : f.waves.S₁ i ^ 2 + f.waves.C i ^ 2 = 1 := TorusSpace.circle _
    rw [f.product i,←f.waves.add_c,←f.waves.add_s]
    change f.other i * f.waves.S₁ i * _ = f.other i * (1 + f.waves.C i) * _
    exact (identity _ _ _ _ _ he).1
  sin k i := by
    have he : f.waves.S₁ i ^ 2 + f.waves.C i ^ 2 = 1 := TorusSpace.circle _
    rw [f.product i,←f.waves.add_c,←f.waves.add_s]
    change f.other i * f.waves.S₁ i * _ = f.other i * (1 + f.waves.C i) * _
    exact (identity _ _ _ _ _ he).2

theorem wedge (i : Fin d) (j : Fin 3) :
    f.pulses.L * chart.d j (f.pulses.M i) - f.pulses.M i * chart.d j f.pulses.L =
    if j = f.axis i then f.primary * f.other i else 0 := by
  change f.primary * chart.d j (f.other i * sn (f.axis i)) -
    (f.other i * sn (f.axis i)) * chart.d j f.primary = _
  rw [f.product i]
  simp only [Derivation.leibniz,map_add,Derivation.map_one_eq_zero,zero_add,
    smul_eq_mul,d_sn,d_cs]
  split
  · apply eval_ext
    intro x
    have hh := congrArg (eval x) (TorusSpace.circle (f.axis i))
    simp only [map_add,map_pow,map_one] at hh
    simp only [map_add,map_sub,map_mul,map_one,map_neg]
    linear_combination (eval x (f.other i))^2 * hh
  · apply eval_ext
    intro x
    simp only [map_add,map_sub,map_mul,map_one,map_zero]
    ring

end Face
end Torus
#print axioms Torus.Face.plane
#print axioms Torus.Face.line
#print axioms Torus.Face.pulses
#print axioms Torus.Face.wedge
end ADM.LapseShell
