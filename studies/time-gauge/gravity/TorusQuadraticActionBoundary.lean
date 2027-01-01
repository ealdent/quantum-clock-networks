import TorusQuadraticActionLimit

/-! # A spectator ladder only sees the artificial cutoff boundary -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

namespace Action

def edge (s c : ℝ) (A : Finset Site) (j : AllMode) (N : ℕ) (t : ℝ) :
    Space →L[ℂ] Space :=
  core s c A N t * annihilation j N - annihilation j N * core s c A N t

theorem edge_zero (s c : ℝ) (A : Finset Site) (j : AllMode)
    (hj : ∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+4 ≤ N) :
    edge s c A j N t x = 0 := by
  simp only [edge,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    sub_eq_zero,core,ContinuousLinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul]
  rw [CCR.count_down _ _ hx (by omega),CCR.count_down _ _ hx (by omega),
    CCR.link_lower_raise _ _ hx (by omega),CCR.link_lower_lower _ _ hx (by omega)]
  simp only [Pair.left,Pair.right,if_neg (hj i hi _),add_zero]

theorem adjoint_edge_zero (s c : ℝ) (A : Finset Site) (j : AllMode)
    (hj : ∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+4 ≤ N) :
    (edge s c A j N t).adjoint x = 0 := by
  simp only [edge,map_sub,CCR.adjoint_mul,core_sa,annihilation_adjoint]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    sub_eq_zero,core,ContinuousLinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul]
  rw [CCR.count_up _ _ hx (by omega),CCR.count_up _ _ hx (by omega),
    CCR.link_raise_raise _ _ hx (by omega),CCR.link_raise_lower _ _ hx (by omega)]
  simp only [Pair.left,Pair.right,if_neg (hj i hi _),add_zero]

theorem edge_bound (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ j : AllMode, ∀ (N : ℕ) (t : ℝ), |t| ≤ a →
      ‖edge s c A j N t‖ ≤ C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := core_bound s c A a
  refine ⟨2*C,by positivity,fun j N t ht => ?_⟩
  have h₁ := (norm_mul_le (core s c A N t) (annihilation j N)).trans
    (mul_le_mul (h N t ht) (annihilation_norm _ _) (norm_nonneg _) (by positivity))
  have h₂ := (norm_mul_le (annihilation j N) (core s c A N t)).trans
    (mul_le_mul (annihilation_norm _ _) (h N t ht) (norm_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem shell {C X Y q : ℝ} (hN : 8 ≤ N) (hq : 0 ≤ q)
    (hb : (((N-4:ℕ):ℝ)+1)^2 * q ≤ C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) * X * Y) :
    q ≤ 4*C * X * Y / Real.sqrt ((N:ℝ)+1) := by
  have hn : (N:ℝ) ≤ 2 * ((N-4:ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 2*(N-4) by omega)
  have hh : ((N:ℝ)+1)^2 ≤ 4*(((N-4:ℕ):ℝ)+1)^2 := by
    rw [show 4*(((N-4:ℕ):ℝ)+1)^2 = (2*(((N-4:ℕ):ℝ)+1))^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt ((N:ℝ)+1))).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ((N:ℝ)+1)^2)).mp
  calc
    _ = ((N:ℝ)+1)^2 * q * Real.sqrt ((N:ℝ)+1) := by ring
    _ ≤ 4*(C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) * X * Y) * Real.sqrt ((N:ℝ)+1) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_right hh hq).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by norm_num))
    _ = _ := by
      rw [show 4*(C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) * X * Y) * Real.sqrt ((N:ℝ)+1) =
        4*C*((N:ℝ)+1)*X*Y*(Real.sqrt ((N:ℝ)+1))^2 by ring,Real.sq_sqrt (by positivity)]
      ring

theorem edge_weight (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ j : AllMode, (∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) →
      ∀ N : ℕ, 8 ≤ N → ∀ t : ℝ, |t| ≤ a → ∀ x y : Space,
      ‖⟪x,edge s c A j N t y⟫_ℂ‖ ≤ C * ‖W N x‖ * ‖W N y‖ / Real.sqrt ((N:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := edge_bound s c A a
  refine ⟨4*C,by positivity,fun j hj N hN t ht x y => ?_⟩
  have hw := W_boundary (Nat.sub_le N 4)
    (fun v hv => edge_zero (N:=N) s c A j hj t hv (by omega))
    (fun v hv => adjoint_edge_zero (N:=N) s c A j hj t hv (by omega)) x y
  exact shell hN (norm_nonneg _) (hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h j N t ht) (norm_nonneg _)) (norm_nonneg _)))

#print axioms edge_zero
#print axioms adjoint_edge_zero
#print axioms edge_weight

end Action

end ADM.Quantum.Osgood.Quadratic
