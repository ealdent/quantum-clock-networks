import GowdyGeometryExpanding

/-!
# Flatness classification on the full positive-time domain

For C² periodic vacua, two Riemann components vanishing on any one
circle already imply vanishing of the complete curvature everywhere.
The resulting metric can still have nontrivial global identifications.
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

variable {φ γ : Field}

theorem Special.connection_form (h : Special φ γ) (hφ : Regular φ) (hγ : Regular γ) :
    ∃ (u : Four) (B : ℝ), u ≠ 0 ∧ ∀ p : ℝ × ℝ, 0 < p.1 → ∀ i j k,
      connection φ γ i j k p = expanding u B i j k p := by
  obtain ⟨a,b,d,hb,e⟩ := h
  have hf (p : ℝ × ℝ) (hp : 0 < p.1) : φ p = homogeneous a b p := (e p hp).1
  have hg (p : ℝ × ℝ) (hp : 0 < p.1) : γ p = homogeneous d b p := (e p hp).2
  have ft (p : ℝ × ℝ) (hp : 0 < p.1) : dt φ p = b/p.1 :=
    (dt_congr hf p hp).trans (homogeneous_t _ _ p hp)
  have fx (p : ℝ × ℝ) (hp : 0 < p.1) : dx φ p = 0 :=
    (dx_congr hf p hp).trans (homogeneous_x _ _ p)
  have at0 (p : ℝ × ℝ) (hp : 0 < p.1) : At φ γ p = 0 := by
    rw [At, dt_congr hg p hp, homogeneous_t _ _ p hp, ft p hp, sub_self, zero_div]
  have ax0 (p : ℝ × ℝ) (hp : 0 < p.1) : Ax φ γ p = 0 := by
    rw [Ax, dx_congr hg p hp, homogeneous_x, fx p hp, sub_self, zero_div]
  have be (p : ℝ × ℝ) (hp : 0 < p.1) : base φ γ p = Real.exp (d-a) := by
    rw [base, hf p hp, hg p hp, homogeneous, homogeneous, add_sub_add_right_eq_sub]
  rcases hb with rfl | rfl
  · refine ⟨2,Real.exp (-a) / Real.exp (d-a), by decide, ?_⟩
    intro p hp i j k
    have hy : ratioY φ γ p = p.1^2 * Real.exp (-a) / Real.exp (d-a) := by
      simp [ratioY, fiberY, be p hp, hf p hp, homogeneous]
    rw [connection_eq hφ hγ p hp]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [slots, expanding, at0 p hp, ax0 p hp, hy, Bt, Ct, Bx, Cx, ft p hp, fx p hp]
    field_simp
  · refine ⟨3,Real.exp a / Real.exp (d-a), by decide, ?_⟩
    intro p hp i j k
    have hz : ratioZ φ γ p = p.1^2 * Real.exp a / Real.exp (d-a) := by
      rw [ratioZ, fiberZ, be p hp, hf p hp, homogeneous, Real.exp_add, two_mul,
        Real.exp_add, Real.exp_log hp]
      ring
    have b0 : Bt φ p = 0 := by rw [Bt, ft p hp]; ring
    have c0 : Ct φ p = 1/p.1 := by rw [Ct, ft p hp]; ring
    rw [connection_eq hφ hγ p hp]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [slots, expanding, at0 p hp, ax0 p hp, hz, b0, c0, Bx, Cx, fx p hp]
    field_simp

theorem Special.flat (h : Special φ γ) (hφ : Regular φ) (hγ : Regular γ) : Flat φ γ := by
  obtain ⟨u,B,hu,e⟩ := h.connection_form hφ hγ
  intro p hp i j k l
  have d (a b c r : Four) : partialD r (connection φ γ a b c) p =
      partialD r (expanding u B a b c) p :=
    partialD_congr (fun q hq => e q hq a b c) p hp r
  rw [← expanding_flat hu B p hp i j k l]
  simp only [Riem, riemann, e p hp, d]

theorem flat_iff_special (hφ : Smooth2 φ) (hγ : Regular γ) (hv : Vacuum φ γ)
    (hf : Periodic φ) : Flat φ γ ↔ Special φ γ := by
  have h := (vacuum_iff hφ.regular hγ).mp hv
  refine ⟨fun hz => ?_, fun he => he.flat hφ.regular hγ⟩
  have e : VanishOnSlice φ γ 1 := fun x =>
    ⟨hz (1,x) one_pos 2 3 2 3, hz (1,x) one_pos 3 1 3 1⟩
  exact (e.exceptional hφ.regular hγ h hf one_pos).special hφ hγ h hf one_pos

theorem slice_iff_flat (hφ : Smooth2 φ) (hγ : Regular γ) (hv : Vacuum φ γ)
    (hf : Periodic φ) {t : ℝ} (ht : 0 < t) :
    VanishOnSlice φ γ t ↔ Flat φ γ := by
  have h := (vacuum_iff hφ.regular hγ).mp hv
  exact ⟨fun hz =>
    ((hz.exceptional hφ.regular hγ h hf ht).special hφ hγ h hf ht).flat hφ.regular hγ,
    fun hz x => ⟨hz (t,x) ht 2 3 2 3, hz (t,x) ht 3 1 3 1⟩⟩

#print axioms Special.connection_form
#print axioms Special.flat
#print axioms flat_iff_special
#print axioms slice_iff_flat

end ADM.Gowdy
