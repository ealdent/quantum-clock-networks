import ForcedOnly

/-! # Any ordered extension to mean volume fails

The enlarged space need only be a linear subspace containing the tests
and the volume. No invariance or multiplication law is required there. -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 950000

variable {W T : Submodule ℂ Wave} {u : Interaction} {Λ : ℝ}
  {ℓ q : Wave →ₗ[ℂ] ℂ} {c : ℂ}

def barrier (r : ℝ) : Wave :=
  atom metric.v + (((r^8/3:ℝ):ℂ)) • inverseMoment - ((r^3:ℝ):ℂ) • seed

theorem barrier_pos (r : ℝ) (hr : 0 < r) : PositiveWave (barrier r) := by
  intro z
  refine ⟨region.calculus.value z metric.v + (r^8/3)*(inverseMoment.val z).re - r^3,?_,?_⟩
  · have h := inverseMoment_pos z
    have p := volume_positive z
    rcases le_total (region.calculus.value z metric.v) (r^3) with a|a
    · have e := moment_threshold z (r^3) (r^5) (pow_pos hr _).le
        (by rw [← pow_mul,← pow_mul]) a
      have d := mul_le_mul_of_nonneg_left e (pow_pos hr 3).le
      linarith
    · exact sub_nonneg.mpr (a.trans (le_add_of_nonneg_right (by positivity)))
  · rw [barrier,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_add,Pi.add_apply,
      Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,seed_apply,mul_one,atom_apply,inverseMoment_value,
      Complex.ofReal_re,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]

theorem Ordered.volume_estimate (o : Ordered T q) (hv : atom metric.v ∈ T)
    (hs : seed ∈ T) (ha : inverseMoment ∈ T) (hn : q seed = 1)
    (r : ℝ) (hr : 0 < r) :
    r^3 ≤ (q (atom metric.v)).re + (r^8/3)*(q inverseMoment).re := by
  have e : barrier r ∈ T :=
    T.sub_mem (T.add_mem hv (T.smul_mem _ ha)) (T.smul_mem _ hs)
  have d := nonneg_re (o e (barrier_pos r hr))
  rw [barrier,map_sub,map_add,map_smul,map_smul,hn,smul_eq_mul,smul_eq_mul,
    mul_one,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at d
  exact sub_nonneg.mp d

theorem Axes.no_extension (h : Axes W u Λ) (o : Ordered W ℓ) (hn : ℓ seed = 1)
    (s : EigenTest W ℓ u Λ 1 c) (le : W ≤ T) (hv : atom metric.v ∈ T)
    (e : ∀ p ∈ W, q p = ℓ p) : ¬ Ordered T q := by
  intro oq
  let r := max 1 ((q (atom metric.v)).re + 1)
  have r1 : 1 ≤ r := le_max_left _ _
  have hq : q seed = 1 := (e seed h.one.one).trans hn
  have a := oq.volume_estimate hv (le h.one.one) (le h.moment_mem) hq r
    (zero_lt_one.trans_le r1)
  rw [e _ h.moment_mem,h.zero o s,mul_zero,add_zero] at a
  have b : r ≤ r^3 := by simpa only [pow_one] using pow_le_pow_right₀ r1 (by decide : 1 ≤ (3:ℕ))
  have d : (q (atom metric.v)).re + 1 ≤ r := le_max_right _ _
  linarith

#print axioms barrier_pos
#print axioms Ordered.volume_estimate
#print axioms Axes.no_extension
end ADM.Quantum.Forced
