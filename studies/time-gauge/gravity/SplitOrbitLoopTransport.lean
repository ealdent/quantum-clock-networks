import SplitOrbitLoopLocal
import SplitOrbitClock

/-! # Exact obstruction for pulses translating the profile by a fixed amount -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit.Loop
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Asymptotics
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

/-- Every input undergoes the same translation of its orbit profile.
The action within the fibres need not be a Gaussian clock. -/
def Translates (A : Pulse) (a : ℝ) : Prop :=
  ∀ v, profile (A v) = profile (U a v)

theorem translates_fiber (F : Fiber.Family) (hF : Fiber.Strong F) :
    Translates (Fiber.act F hF) 0 := by
  intro v
  rw [U_zero]
  apply Lp.ext
  filter_upwards [profile_ae (Fiber.act F hF v), profile_ae v, Fiber.act_ae F hF v]
    with s h₁ h₂ h₃
  rw [h₁, h₂, h₃, LinearIsometryEquiv.norm_map]

theorem translates_act (f : TorusSpace.R) (a : ℝ) : Translates (act f a) a := by
  intro v
  rw [act_apply, profile_R]

variable {A B : Pulse} {a b : ℝ}

theorem Translates.comp (hA : Translates A a) (hB : Translates B b) :
    Translates (B.trans A) (a+b) := by
  intro v
  change profile (A (B v)) = _
  rw [hA, U_add, profile_U a (B v), profile_U a (U b v), hB]

theorem Translates.inverse (hA : Translates A a) : Translates A.symm (-a) := by
  intro v
  apply dist_eq_zero.mp
  rw [← profile_dist_U a, ← U_add, add_neg_cancel, U_zero, ← hA,
    LinearIsometryEquiv.apply_symm_apply, dist_self]

/-- The profile is unchanged after any commutator in this class. -/
theorem Translates.loop_preserves (hA : Translates A a) (hB : Translates B b) :
    Translates (loop A B) 0 := by
  have h := hA.inverse.comp (hB.inverse.comp (hA.comp hB))
  rw [show -a + (-b + (a+b)) = 0 by ring] at h
  exact h

theorem Translates.repeated_profile (hA : Translates A a) (hB : Translates B b)
    (m : ℕ) (v : H) : profile ((loop A B)^[m] v) = profile v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', hA.loop_preserves hB, U_zero, ih]

/-- No pulse accuracy assumption and no constraint on the repetition count. -/
theorem Translates.separation (hA : Translates A a) (hB : Translates B b)
    (m : ℕ) (v : H) (t : ℝ) :
    dist (profile (U t v)) (profile v) ≤ dist (U t v) ((loop A B)^[m] v) := by
  simpa only [hA.repeated_profile hB] using profile_le (U t v) ((loop A B)^[m] v)

theorem no_translation_recovery {ι : Type*} {l : Filter ι} [l.NeBot]
    {A B : ι → Pulse} {a b : ι → ℝ} (hA : ∀ i, Translates (A i) (a i))
    (hB : ∀ i, Translates (B i) (b i)) (m : ι → ℕ)
    {t : ℝ} (ht : t ≠ 0) {v : H} (hv : v ≠ 0) :
    ¬ Tendsto (fun i => (loop (A i) (B i))^[m i] v) l (𝓝 (U t v)) := by
  intro h
  have hp : Tendsto (fun i => profile v) l (𝓝 (profile (U t v))) :=
    ((profile_continuous.tendsto _).comp h).congr
      (fun i => (hA i).repeated_profile (hB i) _ _)
  exact hv (profile_fixed_zero ht v (tendsto_nhds_unique hp tendsto_const_nhds))

theorem translates_local_floor {A B : ℝ → Pulse} {a b : ℝ → ℝ}
    (hA : ∀ ε, Translates (A ε) (a ε)) (hB : ∀ ε, Translates (B ε) (b ε))
    (v : H) {t : ℝ} (ht : 0 < t) {c : ℝ}
    (hc : c < dist (profile (U t v)) (profile v) / t) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, c < profileMiss A B v ε / ε^2 := by
  filter_upwards [profile_displacement_floor ht v hc] with ε he
  rw [profileMiss, (hA ε).loop_preserves (hB ε), U_zero, dist_comm]
  exact he

#print axioms Translates
#print axioms translates_fiber
#print axioms translates_act
#print axioms Translates.comp
#print axioms Translates.inverse
#print axioms Translates.loop_preserves
#print axioms Translates.repeated_profile
#print axioms Translates.separation
#print axioms no_translation_recovery
#print axioms translates_local_floor

end ADM.Split.Finite.GNS.Orbit.Loop
