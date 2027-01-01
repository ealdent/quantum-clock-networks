import TorusMovingUniqueWeak
import TorusMovingTailSlots

/-! # Two-sided stability and weak–strong uniqueness in the classical chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken)
open TorusAtlas.Clip (Window domain mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε ε' D C K P t : ℝ} {u : Atlas s c}
  {d z v : Input} {γ η : ℝ → Input}


namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- One pair of constants works for every weak comparison path and every
shorter interval. The energy compares the second path to the smooth reference. -/
theorem compare_on (hb : LocalBounds u a K C) :
    ∃ D > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ {η : ℝ → Input}, WeakPath u a T η →
      ∀ R : ℝ, R ≤ T → ∀ t, |t| ≤ R → energy u (η t) (γ t) ≤
        Osgood.bound D P R (energy u (η 0) (γ 0)) := by
  obtain ⟨D,hD,P,hP,h⟩ := q.plain_transport hb
  refine ⟨D,hD,P,hP,?_⟩
  intro η hη R hR t ht
  let Y := fun r => detector u T ε γ (weaken (η r))
  have he (r : ℝ) (hr : |r| ≤ T) : Y r = energy u (η r) (γ r) :=
    q.detector_at hr (hη.scale r hr)
  have hp (r : ℝ) (hr : |r| ≤ R) : 0 ≤ Y r ∧ Y r ≤ D / exp 1 ∧
      |deriv Y r| ≤ P * Osgood.phi D (Y r) := by
    have hrt := hr.trans hR
    have ha : deriv Y r = _ := (q.tested_derivative hb.window hη hrt).deriv
    rw [ha,he _ hrt]
    exact h r _ hrt (hη.scale _ hrt) (hη.inside _ hrt)
  have htr : Osgood.Transport D P R Y (deriv Y) :=
    fun r hr => ⟨(hp r hr).1,(hp r hr).2.2⟩
  have hd (r : ℝ) (hr : |r| ≤ R) : DifferentiableAt ℝ Y r :=
    (q.tested_derivative hb.window hη (hr.trans hR)).differentiableAt
  have ha := balance_of_motion ((abs_nonneg t).trans ht) hD hP hd htr
  have hc := Osgood.uniform_cap hD hP le_rfl ha htr (hp t ht).2.1 ht
  rwa [add_zero,he t (ht.trans hR),he 0 q.zero] at hc

/-- The time parameter in this comparison estimate is the actual
elapsed absolute time, including for backward propagation. -/
theorem compare_weak (hb : LocalBounds u a K C) :
    ∃ D > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ {η : ℝ → Input}, WeakPath u a T η →
      ∀ t, |t| ≤ T → energy u (η t) (γ t) ≤
        Osgood.bound D P |t| (energy u (η 0) (γ 0)) := by
  obtain ⟨D,hD,P,hP,h⟩ := q.compare_on hb
  exact ⟨D,hD,P,hP,fun {_} hη t ht => h hη |t| ht t le_rfl⟩

/-- The reference is smooth. The other path is tested against continuous
linear observations of the weakened chart only. -/
theorem unique_weak (hb : LocalBounds u a K C) (hη : WeakPath u a T η)
    (h₀ : γ 0 = η 0) (t : ℝ) (ht : |t| ≤ T) : γ t = η t := by
  obtain ⟨D,hD,P,hP,h⟩ := q.compare_weak hb
  have he := h hη t ht
  rw [h₀,energy_self,Osgood.bound_zero] at he
  have hs := (hη.scale t ht).trans (q.scale_at ht).symm
  have hc := hb.control _ (hη.inside t ht) _ (q.in_domain ht) hs
  exact (hc.eq_of_energy_eq_zero (hb.window.inside _ (hη.inside t ht))
    (hb.window.inside _ (q.in_domain ht)) hs (le_antisymm he hc.pos)).symm

/-- The same estimate for two smooth segments, allowing distinct
open existence intervals. -/
theorem compare (hb : LocalBounds u a K C) :
    ∃ D > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ {ε' : ℝ} {η : ℝ → Input}, Segment u a T ε' η →
      ∀ t, |t| ≤ T → energy u (η t) (γ t) ≤
        Osgood.bound D P |t| (energy u (η 0) (γ 0)) := by
  obtain ⟨D,hD,P,hP,h⟩ := q.compare_weak hb
  exact ⟨D,hD,P,hP,fun {_ _} hη => h hη.weak_path⟩

theorem unique (hb : LocalBounds u a K C) (q' : Segment u a T ε' η)
    (h₀ : γ 0 = η 0) (t : ℝ) (ht : |t| ≤ T) : γ t = η t :=
  q.unique_weak hb q'.weak_path h₀ t ht

#print axioms compare_on
#print axioms compare_weak
#print axioms unique_weak
#print axioms compare
#print axioms unique

end Segment
end ADM.Quantum.Motion.Moving
