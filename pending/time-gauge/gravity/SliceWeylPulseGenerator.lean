import SliceWeylPulseStrong

/-! # The adjoint test on the finite-particle domain determines the strong generator -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
variable {v w : Space}

/-- Testing the adjoint graph needs only the original finite-particle vectors. -/
def Weak (v w : Space) : Prop :=
  ∀ x : Core, ⟪embed (radiation a ha h0 x),v⟫_ℂ = ⟪embed x,w⟫_ℂ

theorem Weak.orbit (hw : Weak ha h0 v w) (x : Core) (t : ℝ) :
    ⟪U a ha h0 t (embed (radiation a ha h0 x)),v⟫_ℂ =
      ⟪U a ha h0 t (embed x),w⟫_ℂ := by
  have h : ⟪v,U a ha h0 t (embed (radiation a ha h0 x))⟫_ℂ =
      ⟪w,U a ha h0 t (embed x)⟫_ℂ := by
    refine ((innerSL ℂ v).hasSum (U_series ha h0 t (radiation a ha h0 x))).unique
      (((innerSL ℂ w).hasSum (U_series ha h0 t x)).congr_fun ?_)
    intro k
    have hpow : (radiation a ha h0 ^ k) (radiation a ha h0 x) =
        radiation a ha h0 ((radiation a ha h0 ^ k) x) := by
      rw [← Module.End.mul_apply,← Module.End.mul_apply,← pow_succ,← pow_succ']
    simp only [innerSL_apply,inner_smul_right,hpow]
    have he := congrArg (starRingEnd ℂ) (hw ((radiation a ha h0 ^ k) x))
    rw [inner_conj_symm,inner_conj_symm] at he
    rw [he]
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h

theorem Weak.weak_deriv (hw : Weak ha h0 v w) (x : Core) (t : ℝ) :
    HasDerivAt (fun r => ⟪embed x,U a ha h0 (-r) v⟫_ℂ)
      ⟪embed x,(-Complex.I) • U a ha h0 (-t) w⟫_ℂ t := by
  have h := (U_deriv ha h0 x t).inner ℂ (hasDerivAt_const t v)
  rw [inner_zero_right,zero_add,inner_smul_left,Complex.conj_I,Weak.orbit ha h0 hw] at h
  have he (s : ℝ) (y : Space) :
      ⟪U a ha h0 s (embed x),y⟫_ℂ = ⟪embed x,U a ha h0 (-s) y⟫_ℂ := by
    simpa only [neg_neg] using (U_law ha h0).reverse_inner (-s) (embed x) y
  simp only [he] at h
  rw [inner_smul_right]
  exact h

theorem Weak.deriv (hw : Weak ha h0 v w) (t : ℝ) :
    HasDerivAt (fun r => U a ha h0 (-r) v)
      ((-Complex.I) • U a ha h0 (-t) w) t := by
  let F : ℝ → Space := fun r => (-Complex.I) • U a ha h0 (-r) w
  have hc : Continuous F :=
    continuous_const.smul ((U_continuous ha h0 w).comp continuous_id.neg)
  let G : ℝ → Space := fun r => v + ∫ s in (0:ℝ)..r, F s
  have hg (r : ℝ) : HasDerivAt G (F r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add v
  have he : (fun r => U a ha h0 (-r) v) = G := by
    funext r
    refine ext_inner_left ℂ fun y => ?_
    refine core_dense.induction_on (p := fun b => ⟪b,U a ha h0 (-r) v⟫_ℂ = ⟪b,G r⟫_ℂ)
      y (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      fun x => ?_
    let Z : ℝ → ℂ := fun s => ⟪embed x,U a ha h0 (-s) v⟫_ℂ - ⟪embed x,G s⟫_ℂ
    have hz (s : ℝ) : HasDerivAt Z 0 s := by
      have h := (hasDerivAt_const s (embed x)).inner ℂ (hg s)
      rw [inner_zero_left,add_zero] at h
      have h1 := (Weak.weak_deriv ha h0 hw x s).sub h
      rw [show (-Complex.I) • U a ha h0 (-s) w = F s from rfl,sub_self] at h1
      exact h1
    have hzr : Z r = Z 0 :=
      isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
        (fun s _ => (hz s).differentiableAt.differentiableWithinAt)
        (fun s _ => (hz s).deriv) (mem_univ _) (mem_univ _)
    have hzero : Z 0 = 0 := by simp [Z,G,U_zero]
    exact sub_eq_zero.mp (hzr.trans hzero)
  rw [he]
  exact hg t

/-- The generator with the sign matching the original radiation field. -/
def generator : Hamiltonian Space := (U_law ha h0).reversed.generator

theorem generator_deriv (v : ↥(generator ha h0).D) (t : ℝ) :
    HasDerivAt (fun r => U a ha h0 r v.val)
      (Complex.I • U a ha h0 t ((generator ha h0).H v)) t := by
  have hd := ((U_law ha h0).reversed.orbit_deriv v (-t)).scomp (h := fun s : ℝ => -s)
    t (hasDerivAt_id' t).fun_neg
  simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using hd

theorem generator_graph (v w : Space) :
    (∃ y : ↥(generator ha h0).D, y.val = v ∧ (generator ha h0).H y = w) ↔
      Weak ha h0 v w := by
  constructor
  · rintro ⟨y,rfl,rfl⟩ x
    have hd := (U_deriv ha h0 x 0).inner ℂ (generator_deriv ha h0 y 0)
    simp only [U_zero,ContinuousLinearMap.one_apply,U_inner,
      inner_smul_left,inner_smul_right,Complex.conj_I] at hd
    have he := hd.unique (hasDerivAt_const 0 _)
    rw [neg_mul,← sub_eq_add_neg,← mul_sub] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)).symm
  · intro hw
    have hu := (U_law ha h0).reversed
    apply (hu.hamiltonian_graph hu.domain_dense v w).mpr
    simpa only [neg_zero,U_zero,ContinuousLinearMap.one_apply] using Weak.deriv ha h0 hw 0

theorem generator_core (x : Core) :
    ∃ y : ↥(generator ha h0).D, y.val = embed x ∧
      (generator ha h0).H y = embed (radiation a ha h0 x) :=
  (generator_graph ha h0 _ _).mpr fun u => radiation_sym ha h0 u x

#print axioms Weak.deriv
#print axioms generator_graph
#print axioms generator_deriv
#print axioms generator_core

end ADM.Slice.Tidal.Fock.Pulse
