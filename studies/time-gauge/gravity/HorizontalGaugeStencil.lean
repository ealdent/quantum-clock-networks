import HorizontalGaugeLaw

/-! # Only one countable local stencil of center points is required -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

namespace Patch

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
def Stencil (r : ℕ) (x v : V) : Set V :=
  {y | ∃ (n i : ℕ), i ∈ Finset.range (r+2) ∧ x + ((i:ℝ)/(2:ℝ)^n) • v = y}

theorem center (r : ℕ) (x v : V) : x ∈ Stencil r x v :=
  ⟨0,0,by simp,by simp⟩

theorem countable (r : ℕ) (x v : V) : (Stencil r x v).Countable := by
  apply (Set.countable_range (fun p : ℕ × ℕ => x + ((p.2:ℝ)/(2:ℝ)^p.1) • v)).mono
  rintro y ⟨n,i,_,rfl⟩
  exact ⟨(n,i),rfl⟩

open Classical in
def select (r : ℕ) (x v : V) (y : V) :=
  if y ∈ Stencil r x v then y else x

theorem select_mem (r : ℕ) (x v y : V) : select r x v y ∈ Stencil r x v := by
  unfold select
  split
  · assumption
  · exact center _ _ _

theorem fixes (r : ℕ) (x v : V) {y : V} (h : y ∈ Stencil r x v) : select r x v y = y :=
  if_pos h

theorem fixes_tape (r : ℕ) (x v : V) (U : Data) :
    (fun n => tape r (U ∘ select r x v) n x v) = (fun n => tape r U n x v) := by
  funext n
  unfold tape
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_apply,fixes r x v ⟨n,i,hi,rfl⟩]

def narrow (r : ℕ) (x v : V) (F : Values) : Values :=
  fun j => F (j.1,select r x v j.2)

def chosen (e : Experiment μ) : Experiment μ where
  U z := e.U z ∘ select e.r e.x e.v
  b z := e.b z ∘ select e.r e.x e.v
  Y z := e.Y z ∘ select e.r e.x e.v
  a z := e.a z ∘ select e.r e.x e.v
  ha z y := e.ha z _
  hb z y := e.hb z _
  r := e.r
  x := e.x
  v := e.v
  sound := e.sound.mono fun z hz => by
    simp only [Reads,fixes_tape,Function.comp_apply,fixes e.r e.x e.v (center _ _ _)]
    exact hz
  sample k z := narrow e.r e.x e.v (e.sample k z)
  velocity k z := narrow e.r e.x e.v (e.velocity k z)
  meas k j := e.meas k (j.1,select e.r e.x e.v j.2)
  rate k j := e.rate k (j.1,select e.r e.x e.v j.2)
  bound k z j := e.bound k z (j.1,select e.r e.x e.v j.2)
  values := e.values.mono fun z hz j => by
    rcases j with ⟨j,y⟩
    specialize hz (j,select e.r e.x e.v y)
    cases j <;> exact hz
  speeds := e.speeds.mono fun z hz j => by
    rcases j with ⟨j,y⟩
    specialize hz (j,select e.r e.x e.v y)
    cases j <;> exact hz

open Slice.Pair

theorem no_stencil (m : MetricLaw μ) (s : Smoothing)
    {D : Submodule ℂ (State μ)} (H : D →ₗ[ℂ] State μ)
    (hH : ∀ x y : D, ⟪H x,y.val⟫_ℂ = ⟪x.val,H y⟫_ℂ)
    (A : Op (State μ)) (ha : IsSelfAdjoint A)
    (x ax : D) (hx : x.val ≠ 0) (had : ax.val = A x.val) :
    ¬ ∀ k (P : Expr), ∃ y : D,
      ActsOn x.val y.val (fun z => P.value (narrow m.r m.x m.v (s.measure k (m.d z) (m.f z)))) ∧
      2 * ((⟪H x,A y.val⟫_ℂ).re - (⟪A x.val,H y⟫_ℂ).re) =
        -2 * (∫ z, P.rate (narrow m.r m.x m.v (s.measure k (m.d z) (m.f z)))
          (narrow m.r m.x m.v (s.velocity k (m.d z) (m.f z))) * ‖x.val z‖^2 ∂μ) :=
  (chosen (m.experiment s)).no_form H hH A ha x ax hx had

#print axioms countable
#print axioms no_stencil
end Patch
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
