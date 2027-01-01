import TorusMovingSkewBase

/-! # A uniform quadratic bound for the five shear contributions -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site)
open TorusAtlas (Atlas Coord weaken shearUnit)
open TorusAtlas.Clip (Window Slots domain domain_iff Plane single)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε B t E J : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

namespace Skew

private theorem component (hB : 1 ≤ B) (hE : 0 ≤ E) {v : ℝ} (hv : v^2 ≤ B*E) :
    |v| ≤ B * sqrt E := by
  have h₀ := zero_le_one.trans hB
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hE,sq B]
  exact hv.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₀ hB) hE)

theorem shear_terms (hB : 1 ≤ B) (hE : 0 ≤ E) (hc : shearGap d z ≤ B * E)
    (L : Differential) (j : Fin 5) (hl : magBand L (.inl j) ≤ B*sqrt E) :
    |2*qGap d z j*L (shearP j) - 2*pGap d z j*L (shearQ j)| ≤ 2*B^2*E := by
  have h := (Finset.single_le_sum (f:=fun i => qGap d z i^2+pGap d z i^2)
    (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)).trans hc
  have hq := component hB hE (v:=qGap d z j)
    ((le_add_of_nonneg_right (sq_nonneg _)).trans h)
  have hp := component hB hE (v:=pGap d z j)
    ((le_add_of_nonneg_left (sq_nonneg _)).trans h)
  have hl' : |L (shearQ j)| + |L (shearP j)| ≤ B*sqrt E := by
    refine le_trans ?_ hl
    exact add_le_add (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
  have h₀ := zero_le_one.trans hB
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(B*sqrt E) * (|L (shearQ j)| + |L (shearP j)|) := by
      rw [add_comm |L (shearQ j)|,mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (abs_nonneg _))
    _ ≤ 2*(B*sqrt E)*(B*sqrt E) := mul_le_mul_of_nonneg_left hl' (by positivity)
    _ = _ := by rw [mul_assoc,← sq,mul_pow,Real.sq_sqrt hE,mul_assoc]

theorem jacobian (hj : ClipBound a J) (x p : Slots) (j : Fin 5) :
    |shearJac a x p j| ≤ J^2 := by
  rw [shearJac,abs_mul,sq]
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hj.2 (x.1 j))
    (by simpa only [Real.norm_eq_abs] using hj.2 (p.1 j))
    (abs_nonneg _) hj.nonnegative

/-- Only the shear part of control enters the bound. -/
theorem penalty (hB : 1 ≤ B) (hj : ClipBound a J) (hd : d ∈ domain s a)
    (hE : 0 ≤ E) (hc : shearGap d z ≤ B * E) (L : Differential)
    (hl : ∀ j : Fin 5, magBand L (.inl j) ≤ B*sqrt E) (x p : Slots) (c : ℝ) :
    |∑ j, (-4/c)*exp d.1*shearJac a x p j*
        (2*qGap d z j*L (shearP j) - 2*pGap d z j*L (shearQ j))| ≤
      10*|(-4/c)| * exp (s+a)*J^2*B^2*E := by
  have hd' : d.1 ≤ s+a := by linarith only [(abs_le.mp (domain_iff.mp hd).1).2]
  have hg (j : Fin 5) : |(-4/c)*exp d.1*shearJac a x p j| ≤
      |(-4/c)| * exp (s+a)*J^2 := by
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd') (abs_nonneg _))
      (jacobian hj x p j) (abs_nonneg _) (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin 5, |(-4/c)| * exp (s+a)*J^2*(2*B^2*E) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hg j) (shear_terms hB hE hc L j (hl j)) (abs_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num; ring

#print axioms shear_terms
#print axioms penalty
end Skew

/-- Uniform in the raw coordinates. No wave-jet estimates are required,
since the two wave contributions agree at each individual site. -/
theorem Segment.skew (q : Segment u a T ε γ) (w : Window u a) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ) (d : Input) (x p : Slots),
      |t| ≤ T → d.1 = s+t → d ∈ domain s a →
      let L := energyJet (detector u T ε γ) (weaken d)
      let E := energy u d (γ t)
      Control u d (γ t) B → (∀ j : Fin 5, magBand L (.inl j) ≤ B * sqrt E) →
        |fullDar a x p L (clockJet u d) - fullDar a x p L (clockJet u (γ t))| ≤ C * E := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  let K := 10*|(-4/c)| * exp (s+a)*J^2*B^2
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro t d x p ht hs hd L E hc hl
  rw [q.skew_eq w hd ht hs x p]
  exact (Skew.penalty hB (show ClipBound a J from hj) hd hc.pos hc.shear L hl x p c).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hc.pos)

#print axioms Segment.skew
end ADM.Quantum.Motion.Moving
