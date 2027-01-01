import RetardedProperIdentify

/-! # Equal lapse, scalar and Chern–Simons histories on distinct metrics -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open Chern.Family

def theta (z : Q) : ℝ := region.calculus.value z Chern.label

theorem path_theta (z : Q) (t : ℝ) : theta (path z t) = theta z := by
  have e := finite_weight (4/3*t) (fixed z (Real.exp (-t) • phi z)) Chern.weight_zero
  rw [ofLabel_eval,ofLabel_eval,zero_mul,Real.exp_zero,one_mul] at e
  rw [theta,path,e,theta,Chern.value_label,Chern.value_label,
    show (g (fixed z (Real.exp (-t) • phi z))).G = (g z).G from rfl]

def Slice (p : R) (z : Q) : Prop :=
  (g z).v = 1 ∧ phi z = p ∧ theta z = 0

private theorem flat_block (p : R) (a b : ℝ) (h : a^2-b^2 = 1) (hp : 0 < a+b) :
    ∃ z : Q, Slice p z ∧ (g z).q = block (constR R a) (constR R b) 0 := by
  let A := constR R a
  let B := constR R b
  have hd : A^2 - (B^2 + 0^2) = 1 := by
    rw [show (0:R)^2=0 by simp,add_zero]
    unfold A B constR
    rw [← map_pow,← map_pow,← map_sub,h,map_one]
  have ha : Admissible (block A B 0) := by
    refine ⟨block_sym _ _ _,?_,?_,?_⟩
    · intro x
      change 0 < eval x 1
      rw [map_one]
      exact one_pos
    · intro x
      change 0 < eval x (1 * (A+B) - 0*0)
      rw [one_mul,zero_mul,sub_zero,map_add]
      exact hp
    · intro x
      rw [block_det,hd,map_one]
      exact one_pos
  let z := config (block A B 0) p ha
  have hq : (g z).q = block A B 0 := rfl
  refine ⟨z,⟨?_,rfl,?_⟩,hq⟩
  · have hv := g_square z
    rw [hq,block_det,hd] at hv
    apply eval_ext
    intro x
    have ev := congrArg (eval x) hv
    rw [map_mul,map_one] at ev
    rw [map_one]
    nlinarith [g_positive z x]
  · have hi : act (block A (-B) (-0)) (g z).q = delta := inverse_block hd
    have hb : (g z).b = block A (-B) (-0) := by
      rw [← delta_act (g z).b,← hi,act_assoc,(g z).reverse,act_delta]
    have hg : (g z).G = levi chart (g z).q (g z).b := rfl
    rw [theta,Chern.value_label,hg,hq,hb,levi_block chart A B 0 0
      (fun i => d_const chart i a) (fun i => by simp [B,d_const])
        (fun i => by simp),coeff_density]
    simp

theorem distinct_slice (p : R) :
    ∃ z y : Q, Slice p z ∧ Slice p y ∧ (g z).q ≠ (g y).q := by
  obtain ⟨z,hz,ez⟩ := flat_block p 1 0 (by norm_num) (by norm_num)
  obtain ⟨y,hy,ey⟩ := flat_block p (5/4) (3/4) (by norm_num) (by norm_num)
  refine ⟨z,y,hz,hy,?_⟩
  rw [ez,ey]
  intro e
  have h := congrArg (eval 0) (congrFun (congrFun e 1) 1)
  change eval 0 (constR R 1 + constR R 0) =
    eval 0 (constR R (5/4) + constR R (3/4)) at h
  rw [map_add,map_add] at h
  change (1:ℝ)+0 = 5/4 + 3/4 at h
  norm_num at h

theorem Slice.profile {p : R} {z : Q} (h : Slice p z) (t : ℝ) :
    sigma (path z t) = Real.exp t • (1:R) ∧ phi (path z t) = Real.exp (-t) • p ∧
      theta (path z t) = 0 := by
  have hs : sigma z = 1 := by
    apply eval_ext
    intro x
    rw [sigma,read_halfDensity,h.1,map_one,Real.sqrt_one]
  rw [path_sigma,hs,path_phi,h.2.1,path_theta,h.2.2]
  exact ⟨rfl,rfl,rfl⟩

#print axioms path_theta
#print axioms distinct_slice
#print axioms Slice.profile
end ADM.Quantum.Retarded
