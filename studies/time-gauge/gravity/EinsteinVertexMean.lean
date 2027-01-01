import EinsteinVertexBase

/-! Fourier selection for one undifferentiated and two differentiated
real waves. The general expression also covers zero and repeated modes. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT
open LocalHessian (sine cosine phase sine_eval cosine_eval)

theorem product_sine_cosine (p q : Lattice) (a b : ℝ) :
    sine p a * cosine q b + sine p a * cosine q b =
      sine (p+q) (a+b) + sine (p-q) (a-b) := by
  apply eval_ext
  intro x
  have hp : phase (p+q) x = phase p x + phase q x := by
    simp [phase,add_mul,Finset.sum_add_distrib]
  have hm : phase (p-q) x = phase p x - phase q x := by
    simp [phase,sub_mul,Finset.sum_sub_distrib]
  simp only [map_add,map_mul,sine_eval,cosine_eval,hp,hm]
  rw [show phase p x + phase q x + (a+b) = phase p x + a + (phase q x + b) by ring,
    show phase p x - phase q x + (a-b) = phase p x + a - (phase q x + b) by ring,
    Real.sin_add (phase p x + a) (phase q x + b),Real.sin_sub]
  ring

def resonance (p : Lattice) (a : ℝ) := if p = 0 then Real.sin a else 0

theorem mean_sine (p : Lattice) (a : ℝ) : avg (sine p a) = resonance p a := by
  have e := mean_cosine p (a + Real.pi/2)
  rw [cosine_quarter,map_neg,Real.cos_add_pi_div_two] at e
  unfold resonance
  split <;> split at e <;> first | contradiction | linarith

theorem mean_sine_cosine (p q : Lattice) (a b : ℝ) :
    avg (sine p a * cosine q b) =
      (resonance (p+q) (a+b) + resonance (p-q) (a-b)) / 2 := by
  have e := congrArg avg (product_sine_cosine p q a b)
  rw [map_add,map_add,mean_sine,mean_sine] at e
  linarith

theorem mean_three (p q r : Lattice) (a b c : ℝ) :
    avg (sine p a * cosine q b * cosine r c) =
      (resonance (p+q+r) (a+b+c) + resonance (p+q-r) (a+b-c) +
      resonance (p-q+r) (a-b+c) + resonance (p-q-r) (a-b-c)) / 4 := by
  have e := congrArg (fun z => avg (z * cosine r c)) (product_sine_cosine p q a b)
  simp only [add_mul,map_add,mean_sine_cosine] at e
  linarith

variable {p q r : Lattice}

theorem mean_closed (h : p+q+r = 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (a b c : ℝ) :
    avg (sine p a * cosine q b * cosine r c) = Real.sin (a+b+c) / 4 := by
  have e₁ : p+q-r ≠ 0 := by
    intro he
    apply hr
    funext i
    have w := congrFun h i
    have v := congrFun he i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at *
    omega
  have e₂ : p-q+r ≠ 0 := by
    intro he
    apply hq
    funext i
    have w := congrFun h i
    have v := congrFun he i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at *
    omega
  have e₃ : p-q-r ≠ 0 := by
    intro he
    apply hp
    funext i
    have w := congrFun h i
    have v := congrFun he i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at *
    omega
  simp only [mean_three,resonance,if_pos h,if_neg e₁,if_neg e₂,if_neg e₃,add_zero]

#print axioms mean_three
#print axioms mean_closed
end ADM.Quantum.EinsteinVertex
