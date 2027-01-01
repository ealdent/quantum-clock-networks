import SliceContinuousGeometrySpeed
import SliceAccuracyProbeBase

/-! # A continuous coefficient for a directional physical reading -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω]
variable {F : Ω → Frame} {z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ} {t : ℝ} {f : Frame}

/-- The tilted directional spatial symbol. -/
def Tilt.w (r : Tilt Ω) : C(Ω,ℝ) :=
  ⟨fun ω => r.m ω / (r.f ω)^2, r.m.continuous.div (r.f.continuous.pow 2)
    (fun ω => pow_ne_zero _ (r.pos ω).ne')⟩

theorem Tilt.Realizes.raised (hr : r.Realizes F z e l) (ω : Ω) :
    l ((F ω).up (slant z e l r.t) l) = r.w ω := by
  have ha := hr.adapted ω
  have h := slant_raise ha (hr.base ω) (hr.admissible ω)
  rw [hr.speed ha,hr.normal,ha.one,one_pow,mul_one,← hr.initial] at h
  exact (eq_div_iff (pow_ne_zero 2 (r.pos ω).ne')).mpr (by rw [mul_comm]; exact h)

theorem Tilt.g_eq (r : Tilt Ω) (ω : Ω) :
    r.g ω = -(r.t^2) * (r.w ω / r.f ω) := by
  rw [r.curve,r.square]
  change _ = -(r.t^2)*((r.m ω/(r.f ω)^2)/r.f ω)
  field_simp [(r.pos ω).ne']
  ring

theorem Tilt.w_eq (r : Tilt Ω) (ω : Ω) :
    r.w ω = -r.g ω * r.f ω / r.t^2 := by
  rw [r.g_eq]
  field_simp [r.ht,(r.pos ω).ne']

theorem Tilt.Realizes.cross (hr : r.Realizes F z e l) (ω η : Ω) :
    l (Sample.Binary.cross (F η) (F ω) (slant z e l r.t) l) =
      r.f ω * (r.w η / r.f η) := by
  change l (Sample.Binary.ratio (F η) (F ω) (slant z e l r.t) •
    (F η).up (slant z e l r.t) l) = _
  rw [map_smul,smul_eq_mul,hr.ratio,hr.raised]
  ring

/-- One ambient reading works for the entire family, including the
actual variation of every tilted normal along every other branch. -/
theorem Tilt.Realizes.reading (hr : r.Realizes F z e l) (ω₀ : Ω) :
    let Z := slant z e l r.t
    ∃ μ : V →L[ℝ] ℝ, (∀ x, μ (Z.2 x) = l x) ∧
      (∀ η ξ, μ (fderiv ℝ (F ξ).n Z (0, l.smulRight ((F η).n Z))) =
        r.f η * (r.w ξ / r.f ξ)) ∧
      (∀ ξ, μ (Z.2 ((F ξ).up Z l)) = r.w ξ) ∧
      ∀ ξ, r.w ξ = -r.g ξ * r.f ξ / r.t^2 := by
  have ha := hr.adapted ω₀
  refine ⟨l.comp (pull (F ω₀) z),fun x => by simp [ha.proj_slant],?_,?_,r.w_eq⟩
  · intro η ξ
    rw [Sample.Binary.mixed_normal (hr.admissible ξ),ContinuousLinearMap.comp_apply,
      ha.proj_slant,hr.cross]
  · intro ξ
    rw [ContinuousLinearMap.comp_apply,ha.proj_slant,hr.raised]


/-- Cross minus raised in the order of the two actual generators.
After multiplying by t² this is the ordered defect row. -/
theorem Tilt.Realizes.row (hr : r.Realizes F z e l) (ω η : Ω) :
    r.t^2 * (l (Sample.Binary.cross (F η) (F ω) (slant z e l r.t) l) -
        l ((F η).up (slant z e l r.t) l)) =
      (r.f * r.g) η - r.f ω * r.g η := by
  rw [hr.cross,hr.raised,ContinuousMap.mul_apply,r.g_eq]
  field_simp [(r.pos η).ne']
  ring

theorem Tilt.Realizes.directed (hr : r.Realizes F z e l) (ha : Adapted z e π α)
    (ω η : Ω) :
    r.t^2 * Accuracy.directed hr.admissible l (l.comp π) (ω,η) =
      (r.f * r.g) η - r.f ω * r.g η := by
  simp only [Accuracy.directed,ContinuousLinearMap.comp_apply,ha.proj_slant]
  exact hr.row ω η

theorem Tilt.Realizes.directed_continuous (hr : r.Realizes F z e l)
    (ha : Adapted z e π α) :
    Continuous (Accuracy.directed hr.admissible l (l.comp π)) := by
  have hc : Continuous (fun p : Ω × Ω => ((r.f * r.g) p.2 - r.f p.1 * r.g p.2) / r.t^2) :=
    by fun_prop
  refine hc.congr ?_
  rintro ⟨ω,η⟩
  dsimp only
  rw [← hr.directed ha ω η]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 r.ht)

#print axioms Tilt.Realizes.raised
#print axioms Tilt.Realizes.row
#print axioms Tilt.Realizes.directed
#print axioms Tilt.Realizes.directed_continuous
#print axioms Tilt.Realizes.reading
end ADM.Slice.ContinuousMeter
