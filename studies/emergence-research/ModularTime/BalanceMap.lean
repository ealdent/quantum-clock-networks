import ModularTime.ClockKernel

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z w : ℂ}

def realizes (z : ℂ) (T : H →L[ℂ] H) :=
  (∀ x ∈ C.graph z, T x.1 = x.2) ∧ (∀ x : H, ⟪C.g,T x⟫_ℂ = 0) ∧
    ∀ x : H, ‖T x‖^2+‖⟪C.g,x⟫_ℂ‖^2+gap z*‖⟪C.k z,x⟫_ℂ‖^2 = ‖x‖^2

omit [CompleteSpace H] in
theorem nonneg_gap (a : z ∈ disc) : 0 ≤ gap z :=
  (member.mp a).eq_or_lt.elim (fun h => (gap_zero h).ge) (fun h => (gap_pos h).le)

theorem exists_leg (z : ℂ) : ∃ T : H →L[ℂ] H, z ∈ disc → C.realizes z T := by
  by_cases b : z ∈ disc
  · obtain ⟨T,t⟩ := budget_extend C.g (C.k z) (nonneg_gap b)
      (C.graph z) (C.compatible b) (by rw [domain_all]; exact C.total) (by
        rintro _ (rfl|⟨w,a,rfl⟩)
        · simp
        simp [inner_smul_right,C.normal])
    exact ⟨T,fun _ => t⟩
  exact ⟨0,fun d => (b d).elim⟩

def leg (z : ℂ) : H →L[ℂ] H := (C.exists_leg z).choose

theorem acts (a : z ∈ disc) : C.realizes z (C.leg z) := (C.exists_leg z).choose_spec a

theorem kills (a : z ∈ disc) : C.leg z C.g = 0 :=
  (C.acts a).1 (C.g,0) (Or.inl rfl)

theorem diagonal (a : z ∈ disc) (b : ‖w‖ < 1) :
    C.leg z (C.k w) = pivot z w • C.k w :=
  (C.acts a).1 (C.k w,pivot z w • C.k w) (Or.inr ⟨w,b,rfl⟩)

theorem contract (a : z ∈ disc) (x : H) : ‖C.leg z x‖ ≤ ‖x‖ := by
  nlinarith [(C.acts a).2.2 x,sq_nonneg ‖⟪C.g,x⟫_ℂ‖,norm_nonneg x,
    mul_nonneg (nonneg_gap a) (sq_nonneg ‖⟪C.k z,x⟫_ℂ‖)]

end Frame

end ModularTime.Comparison.Noise
end
