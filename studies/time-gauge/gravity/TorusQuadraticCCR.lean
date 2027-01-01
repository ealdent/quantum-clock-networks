import TorusQuadraticCCRDefect

/-! # Quantitative cutoff error for the quadratic ladder equations -/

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
variable {s c t a : ℝ} {x : Space} {n N : ℕ} {A : Finset Site} {i : Site}

private theorem coeff_bound (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ D > (0:ℝ), ∀ i ∈ A, ∀ t : ℝ, |t| ≤ a →
      |Pair.A (Pair.gain s c i) t| + |Pair.B (Pair.gain s c i) t| ≤ D := by
  let f (i : Site) (t : ℝ) :=
    |Pair.A (Pair.gain s c i) t| + |Pair.B (Pair.gain s c i) t|
  have h : Continuous (fun t => ∑ i ∈ A, f i t) := by
    unfold f Pair.A Pair.B
    fun_prop
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=-a) (b:=a)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨|D|+1,by positivity,fun i hi t ht => ?_⟩
  have hf : f i t ≤ ∑ j ∈ A, f j t :=
    Finset.single_le_sum (f := fun j => f j t) (fun j _ => by unfold f; positivity) hi
  have he := hD t (abs_le.mp ht)
  rw [Real.norm_eq_abs] at he
  exact hf.trans ((le_abs_self _).trans (he.trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))

private theorem norm_aux (R T J : Space →L[ℂ] Space) (u v : ℝ) (K D : ℝ)
    (hK : 0 < K) (hD : 0 < D) (hR : ‖R‖ ≤ K * ((N:ℝ)+1))
    (hT : ‖T‖ ≤ Real.sqrt ((N:ℝ)+1)) (hJ : ‖J‖ ≤ Real.sqrt ((N:ℝ)+1))
    (h : |u| + |v| ≤ D) :
    ‖R*T - T*R + ((u:ℂ) • T + (v:ℂ) • J)‖ ≤
      (2*K+D)*((N:ℝ)+1)*Real.sqrt ((N:ℝ)+1) := by
  have h₁ := (norm_mul_le R T).trans
    (mul_le_mul hR hT (norm_nonneg _) (by positivity))
  have h₂ := (norm_mul_le T R).trans
    (mul_le_mul hT hR (norm_nonneg _) (by positivity))
  have h₃ : ‖(u:ℂ) • T + (v:ℂ) • J‖ ≤ D * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul_of_nonneg_left hT (abs_nonneg u))
      (mul_le_mul_of_nonneg_left hJ (abs_nonneg v))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (h.trans (le_mul_of_one_le_right hD.le (by simp))) (Real.sqrt_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  ring

/-- One bound for all active slots and both signs throughout any fixed time window. -/
theorem defect_bound (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ i ∈ A, ∀ (b : Bool) (N : ℕ) (t : ℝ), |t| ≤ a →
      ‖defect s c A i b N t‖ ≤ C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) := by
  obtain ⟨K,hK,hR⟩ := core_bound s c A a
  obtain ⟨D,hD,h⟩ := coeff_bound s c A a
  refine ⟨2*K+D,by positivity,fun i hi b N t ht => ?_⟩
  exact norm_aux _ _ _ _ _ K D hK hD (hR N t ht) (annihilation_norm _ _)
    (creation_norm _ _ _) (h i hi t ht)

/-- Apply the global operator bound to the two high-sector remainders only. -/
theorem defect_pair_bound (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ i ∈ A, ∀ (b : Bool) (N : ℕ) (t : ℝ), |t| ≤ a →
      ∀ (x y x₀ y₀ : Space) (n : ℕ), ParticleCap x₀ n → ParticleCap y₀ n → n+4 ≤ N →
        ‖⟪x,defect s c A i b N t y⟫_ℂ‖ ≤
          C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) * ‖x-x₀‖ * ‖y-y₀‖ := by
  obtain ⟨C,hC,h⟩ := defect_bound s c A a
  refine ⟨C,hC,fun i hi b N t ht x y x₀ y₀ n hx hy hn => ?_⟩
  rw [defect_pair s c hi b t x y hx hy hn]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((defect s c A i b N t).le_of_opNorm_le (h i hi b N t ht) (y-y₀))
      (norm_nonneg _)).trans_eq ?_)
  ring

#print axioms defect_bound
#print axioms defect_pair_bound

end ADM.Quantum.Osgood.Quadratic
