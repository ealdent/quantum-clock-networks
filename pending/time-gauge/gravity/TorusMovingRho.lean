import TorusMovingRhoWeak

/-! # Scalar curvature differences in the strong torus atlas

All four endpoints lie in one neighbourhood. The constant is chosen
before the requested accuracy of the mean. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Finset
open scoped Topology
open TorusAtlas (Atlas Ball frame)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c : ℝ}

/-- The metric displacement can include any constant shears. In the
four-point estimate only its value as a tensor field must be preserved.
In particular there are no conditions on the momentum displacements. -/
theorem rho_bounds (u : Atlas s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ S ∈ 𝓝 (center s),
      (∀ d ∈ S, ∀ z ∈ S, RhoPair u d z C ε) ∧
      (∀ d ∈ S, ∀ z ∈ S, ∀ d' ∈ S, ∀ z' ∈ S,
        frame (d.2.1 - z.2.1) = frame (d'.2.1 - z'.2.1) →
        L ((rho (u.core d) - rho (u.core z)) - (rho (u.core d') - rho (u.core z'))) ≤
          C * (‖d - d'‖ + ‖z - z'‖) * H2 (frame (d.2.1 - z.2.1))) := by
  obtain ⟨K,hK,T,hT,hb⟩ := Rho.rho_est u
  refine ⟨max K 648,lt_max_of_lt_left hK,?_⟩
  intro ε hε
  obtain ⟨U,hU,ht⟩ := Rho.tested u (lt_min hε one_pos)
  have hδ : min ε 1 ≤ max K 648 :=
    (min_le_right _ _).trans ((show (1:ℝ) ≤ 648 by norm_num).trans (le_max_right _ _))
  refine ⟨T ∩ U,inter_mem hT hU,?_,?_⟩
  · intro d hd z hz
    have hw := ht d hd.2 z hz.2
    refine ⟨((hb d hd.1 z hz.1).1.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Rho.h2 _))),?_,?_,
      hw.1.trans (mul_le_mul_of_nonneg_right hδ (Rho.h1 _))⟩
    · intro f
      rw [mul_add]
      exact (hw.2 f).trans (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right hδ (L_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (W_nonneg _))) (Rho.h1 _))
    · have hm := hw.2 1
      rw [one_mul,L_one,Rho.W_grad_one,mul_one,mul_zero,add_zero] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Rho.h1 _))
  · intro d hd z hz d' hd' z' hz' hx
    exact ((hb d hd.1 z hz.1).2 d' hd'.1 z' hz'.1 hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Rho.step_nonneg _ _ _ _)) (Rho.h2 _))

#print axioms rho_bounds
end ADM.Quantum.Motion.Moving
