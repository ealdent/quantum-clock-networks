import YamabeNonlocal

/-! An explicit family on the overlap with the local Chern chart.
The common region contains nonflat metrics of strictly negative constant
scalar curvature for every prescribed negative scalar curvature. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open Chern.Family

section
variable {S : Type} [CommRing S] [Algebra ℝ S] (D : Chart S)

private theorem scalar_formula (a x y s t p q r : S) :
    pair (block a (-x) (-y)) (ricci D (coeff s t p q r)) =
      -2 * (p^2+q^2-r^2) + 4*a*(p*s+q*t) - 4*r*(x*t+y*s)
        - 2*x*D.d 0 s + 2*y*D.d 0 t := by
  simp [pair,block,ricci,coeff,trace,diag,act,slice,dT,jac,Fin.sum_univ_three]
  ring

theorem scalar_block (a x y : S) (h : a^2-(x^2+y^2)=1)
    (da : ∀ i, D.d i a = 0)
    (dx : ∀ i, D.d i x = if i = 0 then -y else 0)
    (dy : ∀ i, D.d i y = if i = 0 then x else 0) :
    pair (block a (-x) (-y))
      (ricci D (levi D (block a x y) (block a (-x) (-y)))) = -(half S)*(x^2+y^2) := by
  rw [levi_block D _ _ _ 1 da (by simpa using dx) (by simpa using dy),scalar_formula]
  simp only [mul_one,Derivation.leibniz,smul_eq_mul,d_half,dx,dy,if_true,mul_zero,add_zero]
  calc
    _ = (2*half S)*(half S)*(x^2+y^2)*(a^2-(x^2+y^2)) - 2*half S*(x^2+y^2) := by ring
    _ = _ := by rw [h,mul_one,show (2*half S) * half S = half S by rw [two_half,one_mul]]; ring
end

local notation "κ" => algebraMap ℝ R

theorem helical_unit {a b : ℝ} (h : a^2-b^2=1) {z : Q}
    (hq : (g z).q = block (κ a) (X b) (Y b 1)) : UnitMetric z (-(1/2)*b^2) := by
  have he : (1:ℝ)^2 = 1 := one_pow _
  have hi : act (block (κ a) (-(X b)) (-(Y b 1))) (g z).q = delta := by
    rw [hq]
    exact inverse_block (helical_det h he)
  have hb : (g z).b = block (κ a) (-(X b)) (-(Y b 1)) := by
    rw [← delta_act (g z).b, ← hi, act_assoc, (g z).reverse, act_delta]
  have dx (i : I) : chart.d i (X b) = if i = 0 then -(Y b 1) else 0 := by
    simp only [X,Y,map_one,one_mul,Derivation.leibniz,smul_eq_mul,
      Derivation.map_algebraMap,d_cs,mul_zero,add_zero]
    split <;> ring
  have dy (i : I) : chart.d i (Y b 1) = if i = 0 then X b else 0 := by
    simp only [X,Y,map_one,one_mul,Derivation.leibniz,smul_eq_mul,
      Derivation.map_algebraMap,d_sn,mul_zero,add_zero]
    split <;> ring
  have hv : (g z).v = 1 := by
    apply eval_ext
    intro x
    have e := congrArg (eval x) (g_square z)
    rw [hq,block_det,helical_det h he,map_mul,map_one] at e
    rw [map_one]
    nlinarith [g_positive z x]
  refine ⟨by rw [hv,avg_one],?_,by nlinarith [sq_nonneg b]⟩
  have hG : (g z).G = levi chart (g z).q (g z).b := rfl
  rw [Metric.ric,hG,hq,hb,scalar_block chart _ _ _ (helical_det h he)
    (fun i => d_const chart i a) dx dy,radius b he,map_mul,map_neg]
  rfl

theorem overlap_negative (φ : R) {k : ℝ} (hk : k < 0) :
    ∃ z : Q, phi z = φ ∧ ShapeTime.Regular z ∧ UnitMetric z k := by
  let b := Real.sqrt (-2*k)
  let a := Real.sqrt (1+b^2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have h : a^2-b^2=1 := by unfold a; rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨z,hφ,hq,_,hr⟩ := ShapeTime.helix_regular φ a b ha hb h
  have he := helical_unit h hq
  rw [show -(1/2)*b^2=k by unfold b; rw [Real.sq_sqrt (by linarith)]; ring] at he
  exact ⟨z,hφ,hr,he⟩

#print axioms scalar_block
#print axioms helical_unit
#print axioms overlap_negative
end ADM.Quantum.Yamabe
