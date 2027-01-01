import GowdyCauchyFlow
import GowdyGeometry

/-!
# The vacuum constraint and curvature at the level of Cauchy data

The proper domain of uniqueness is the positive-area half-plane. A
single number c fixes the integration constant of γ at (s,0).
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Real
set_option maxHeartbeats 750000

variable {d : Data} {s t c : ℝ} {φ γ ψ η : Field}

def Data.exceptional (d : Data) : Prop :=
  ∃ a b : ℝ, (b = 0 ∨ b = 2) ∧ ∀ x : ℝ, d.g x = a ∧ d.p x = b

theorem Trace.exceptional_iff (h : Trace d s φ) : Exceptional φ s ↔ d.exceptional := by
  unfold Exceptional Data.exceptional
  simp only [fun x => (h x).1,fun x => (h x).2]

/-- No wave equation, gamma constraints, or curvature assumptions are built into the data. -/
structure Development (d : Data) (s c : ℝ) (φ γ : Field) : Prop where
  field : Smooth2 φ
  potential : Smooth2 γ
  vacuum : Vacuum φ γ
  torus : Toroidal φ γ
  trace : Trace d s φ
  base : γ (s,0) = c

namespace Development
variable (h : Development d s c φ γ)
include h

theorem reduced : Reduced φ γ :=
  (vacuum_iff_C2 h.field h.potential).mp h.vacuum

theorem wave : Solves φ := fun p hp => (h.reduced p hp).1

theorem periodic : Periodic φ := (toroidal_iff.mp h.torus).1

theorem necessary (hs : 0 < s) : d.Circle ∧ d.momentum = 0 := by
  refine ⟨h.trace.circle h.periodic hs, ?_⟩
  rw [← h.trace.charge]
  exact (periodic_iff_charge h.field.regular h.potential.regular h.reduced
    h.periodic hs).mp (toroidal_iff.mp h.torus).2

theorem unique (k : Development d s c ψ η) (hs : 0 < s) :
    EqOn φ ψ halfPlane ∧ EqOn γ η halfPlane := by
  have e := h.trace.unique k.trace h.field k.field h.wave k.wave h.periodic k.periodic hs
  have z : Reduced φ η := by
    intro p hp
    refine ⟨h.wave p hp,?_⟩
    simp only [energy,flux,dt_congr (fun _ hq => e hq) p hp,dx_congr (fun _ hq => e hq) p hp]
    exact (k.reduced p hp).2
  have w := (vacuum_iff_C2 h.field k.potential).mpr z
  refine ⟨e, fun p hp => ?_⟩
  rw [reconstruction_unique h.field h.potential.regular h.vacuum hs p hp,
    reconstruction_unique h.field k.potential.regular w hs p hp,h.base,k.base]

theorem curved_iff (hs : 0 < s) : CurvedSlices φ γ ↔ ¬ d.exceptional :=
  (curved_iff_nonexceptional h.field h.potential.regular h.vacuum h.periodic hs).trans
    (not_congr h.trace.exceptional_iff)

theorem flat_iff (hs : 0 < s) : Flat φ γ ↔ d.exceptional := by
  rw [← h.trace.exceptional_iff]
  constructor
  · intro hz
    exact ((slice_iff_flat h.field h.potential.regular h.vacuum h.periodic hs).mpr hz).exceptional
      h.field.regular h.potential.regular h.reduced h.periodic hs
  · intro he
    exact (he.special h.field h.potential.regular h.reduced h.periodic hs).flat
      h.field.regular h.potential.regular

theorem curved_of_variation (hs : 0 < s) {x y : ℝ}
    (hne : d.g x ≠ d.g y ∨ d.p x ≠ d.p y) : CurvedSlices φ γ := by
  rw [h.curved_iff hs]
  rintro ⟨_,_,_,hz⟩
  exact hne.elim (fun h₀ => h₀ ((hz x).1.trans (hz y).1.symm))
    (fun h₀ => h₀ ((hz x).2.trans (hz y).2.symm))

end Development

namespace Data

def gamma (d : Data) (s c : ℝ) : Field := reconstruct (d.solution s) c s

theorem cover (d : Data) (hs : 0 < s) (c : ℝ) :
    Smooth2 (d.gamma s c) ∧ Vacuum (d.solution s) (d.gamma s c) ∧ d.gamma s c (s,0) = c :=
  reconstruction (d.solution_c2 hs) (d.solution_wave hs) hs c

/-- The jump on every slice, even for globally incompatible data. -/
theorem jump (h : d.Circle) (hs : 0 < s) (ht : 0 < t) (c x : ℝ) :
    d.gamma s c (t,x+2*π) - d.gamma s c (t,x) = d.momentum := by
  obtain ⟨hg,hv,_⟩ := d.cover hs c
  rw [jump_eq_charge (d.solution_c2 hs).regular hg.regular
    ((vacuum_iff_C2 (d.solution_c2 hs) hg).mp hv) (d.solution_period h hs) ht,
    conserved h hs ht]

theorem periodic_iff (h : d.Circle) (hs : 0 < s) (c : ℝ) :
    Periodic (d.gamma s c) ↔ d.momentum = 0 := by
  constructor
  · intro hp
    rw [← jump h hs hs c 0, hp s hs, sub_self]
  · intro hz t ht x
    exact sub_eq_zero.mp ((jump h hs ht c x).trans hz)

theorem develop (h : d.Circle) (hz : d.momentum = 0) (hs : 0 < s) (c : ℝ) :
    Development d s c (d.solution s) (d.gamma s c) := by
  obtain ⟨hg,hv,hc⟩ := d.cover hs c
  exact ⟨d.solution_c2 hs, hg, hv,
    toroidal_iff.mpr ⟨d.solution_period h hs,(periodic_iff h hs c).mpr hz⟩,
    d.solution_initial hs,hc⟩

end Data

theorem exists_development_iff (d : Data) (hs : 0 < s) (c : ℝ) :
    (∃ φ γ, Development d s c φ γ) ↔ d.Circle ∧ d.momentum = 0 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.necessary hs
  · rintro ⟨hp,hz⟩
    exact ⟨_,_,Data.develop hp hz hs c⟩

theorem exists_curved_development_iff (d : Data) (hs : 0 < s) (c : ℝ) :
    (∃ φ γ, Development d s c φ γ ∧ CurvedSlices φ γ) ↔
      d.Circle ∧ d.momentum = 0 ∧ ¬ d.exceptional := by
  constructor
  · rintro ⟨_,_,h,hk⟩
    exact ⟨(h.necessary hs).1,(h.necessary hs).2,(h.curved_iff hs).mp hk⟩
  · rintro ⟨hp,hz,he⟩
    have h := Data.develop hp hz hs c
    exact ⟨_,_,h,(h.curved_iff hs).mpr he⟩

/-- Construct the metric and classify all competing solutions in the
same chart at once. No conditions at zero area are imposed. -/
theorem global_cauchy (h : d.Circle) (hz : d.momentum = 0) (hs : 0 < s) (c : ℝ) :
    Development d s c (d.solution s) (d.gamma s c) ∧
    (∀ t, 0 < t → charge (d.solution s) t = 0) ∧
    (CurvedSlices (d.solution s) (d.gamma s c) ↔ ¬ d.exceptional) ∧
    (Flat (d.solution s) (d.gamma s c) ↔ d.exceptional) ∧
    ∀ φ γ, Development d s c φ γ →
      EqOn φ (d.solution s) halfPlane ∧ EqOn γ (d.gamma s c) halfPlane := by
  have w := Data.develop h hz hs c
  exact ⟨w, fun _ ht => (Data.conserved h hs ht).trans hz, w.curved_iff hs, w.flat_iff hs,
    fun _ _ k => k.unique w hs⟩

#print axioms Trace.exceptional_iff
#print axioms Development.reduced
#print axioms Development.wave
#print axioms Development.periodic
#print axioms Development.necessary
#print axioms Development.unique
#print axioms Development.curved_iff
#print axioms Development.flat_iff
#print axioms Development.curved_of_variation
#print axioms Data.cover
#print axioms Data.jump
#print axioms Data.periodic_iff
#print axioms Data.develop
#print axioms exists_development_iff
#print axioms exists_curved_development_iff
#print axioms global_cauchy
end ADM.Gowdy.Cauchy
