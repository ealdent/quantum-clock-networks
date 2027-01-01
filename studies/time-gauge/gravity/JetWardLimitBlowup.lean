import JetWardLimitCollar

/-! # Off-shell obstruction for a single normal excitation -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000

namespace Stage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Stage E)

/-- The bare commutator evaluated on a one-normal excitation. -/
def signal (f g h : R) := A.bracket f g (A.H h A.seed)

/-- The possible cost of retaining the commutator. -/
def fourth (f g h : R) := A.H h (A.H h (A.bracket f g A.seed))

theorem remainder (f g h : R) :
    ‖A.signal f g h - A.nest f g h‖^2 ≤
      ‖A.bracket f g A.seed‖ * ‖A.fourth f g h‖ := by
  rw [signal,nest,sub_sub_cancel,← real_inner_self_eq_norm_sq,A.symm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem decompose (f g h : R) :
    ‖A.signal f g h‖ ≤ ‖A.nest f g h‖ + ‖A.signal f g h - A.nest f g h‖ := by
  rw [add_comm]
  exact norm_le_norm_sub_add _ _

theorem matrix (f g h : R) (v : E) :
    |⟪v,A.signal f g h⟫_ℝ| ≤ ‖v‖ * ‖A.nest f g h‖ +
      ‖A.H h v‖ * ‖A.bracket f g A.seed‖ := by
  have he : ⟪v,A.signal f g h⟫_ℝ =
      ⟪v,A.nest f g h⟫_ℝ + ⟪A.H h v,A.bracket f g A.seed⟫_ℝ := by
    rw [A.symm,← inner_add_right,nest,sub_add_cancel]
    rfl
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))

end Stage

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

structure Collapse (A : Scheme E) : Prop where
  seed : ∀ f g, Fades (fun n => (A n).bracket f g (A n).seed)
  nested : ∀ f g h, Fades (fun n => (A n).nest f g h)

theorem collapse (ha : WeakLocal A) (hc₂ : Caps (fun n => (A n).two))
    (hc₃ : Caps (fun n => (A n).three)) (hg₂ : Growth (fun n => (A n).two))
    (hg₃ : Growth (fun n => (A n).three)) (hs₂ : Spatial (fun n => (A n).two))
    (hs₃ : Spatial (fun n => (A n).three)) : Collapse A :=
  ⟨two_limit ha hc₂ hg₂ hs₂,three_limit ha hc₃ hg₃ hs₃⟩

namespace Collapse
variable (hA : Collapse A)
include hA

theorem cost (f g h : R) {γ η : ℝ} (he : 0 < η) (hd : η < γ)
    (hw : ∀ᶠ n in atTop, γ ≤ ‖(A n).signal f g h‖) :
    ∀ᶠ n in atTop, (γ-η)^2 ≤ ‖(A n).bracket f g (A n).seed‖ * ‖(A n).fourth f g h‖ := by
  have ht : Tendsto (fun n => ‖(A n).nest f g h‖) atTop (𝓝 0) := hA.nested f g h
  filter_upwards [hw,ht.eventually (gt_mem_nhds he)] with n hn hsmall
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hd.le)
    (show γ - η ≤ ‖(A n).signal f g h - (A n).nest f g h‖ by
      linarith [(A n).decompose f g h]) 2).trans ((A n).remainder f g h)

theorem blowup (f g h : R) {γ : ℝ} (hg : 0 < γ)
    (hw : ∀ᶠ n in atTop, γ ≤ ‖(A n).signal f g h‖) :
    Tendsto (fun n => ‖(A n).fourth f g h‖) atTop atTop := by
  have ht : Tendsto (fun n => ‖(A n).bracket f g (A n).seed‖) atTop (𝓝 0) :=
    hA.seed f g
  refine tendsto_atTop.2 fun b => ?_
  have ht' := ht.mul_const b
  rw [zero_mul] at ht'
  have hp : 0 < (γ - γ/2)^2 := pow_pos (sub_pos.mpr (half_lt_self hg)) 2
  filter_upwards [hA.cost f g h (half_pos hg) (half_lt_self hg) hw,
    ht'.eventually (gt_mem_nhds hp)] with n hlo hhi
  exact (lt_of_mul_lt_mul_left (lt_of_lt_of_le hhi hlo) (norm_nonneg _)).le

theorem vanishing (f g h : R) (hf : Capped (fun n => (A n).fourth f g h)) :
    Fades (fun n => (A n).signal f g h) := by
  obtain ⟨B,_,hB⟩ := hf
  have ht : Tendsto (fun n => ‖(A n).bracket f g (A n).seed‖) atTop (𝓝 0) :=
    hA.seed f g
  have hq : Tendsto (fun n => ‖(A n).signal f g h - (A n).nest f g h‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => ((A n).remainder f g h).trans
      (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)))
      (by simpa only [zero_mul] using ht.mul_const B)
  have hu : Tendsto (fun n => ‖(A n).nest f g h‖) atTop (𝓝 0) := hA.nested f g h
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (A n).decompose f g h)
    (by simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,add_zero] using hu.add hq.sqrt)

theorem weak (f g h : R) {v : ∀ n, E n} (hv : Capped v)
    (hh : Capped (fun n => (A n).H h (v n))) :
    Tendsto (fun n => ⟪v n,(A n).signal f g h⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := hv
  obtain ⟨D,_,hd⟩ := hh
  have ht : Tendsto (fun n => ‖(A n).bracket f g (A n).seed‖) atTop (𝓝 0) :=
    hA.seed f g
  have hu : Tendsto (fun n => ‖(A n).nest f g h‖) atTop (𝓝 0) := hA.nested f g h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero (fun n => abs_nonneg _) (fun n => ((A n).matrix f g h (v n)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _))))
    (by simpa only [mul_zero,add_zero] using (hu.const_mul C).add (ht.const_mul D))

/-- The shift conclusion requires the indicated control of the closure error. -/
theorem shift (f g h : R) (hf : Capped (fun n => (A n).fourth f g h))
    {v : ∀ n, E n} (herr : Fades (fun n => v n - (A n).signal f g h)) : Fades v := by
  have hu := herr.add (hA.vanishing f g h hf)
  simpa only [sub_add_cancel] using hu

#print axioms cost
#print axioms blowup
#print axioms vanishing
#print axioms weak
#print axioms shift
end Collapse
#print axioms collapse
end ADM.Quantum.JetWard.Regulated
