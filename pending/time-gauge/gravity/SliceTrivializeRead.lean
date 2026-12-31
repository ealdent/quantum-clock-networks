import SliceTrivializeBase
import SliceContinuousAlgebraBase

/-! # Constructing a common event readout from transported local data -/
noncomputable section
namespace ADM.Slice.Trivialize
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily Along)
open Endpoint.TwoSite (FitsAt Fits Pulses periodic probe)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}

namespace Transport

variable (T : Transport E)

/-- Conjugate the on-surface reading to the anchor. -/
def back (A : Surface) (L : Op E) : Op E :=
  (T.move 0 A).toLinearIsometry.toContinuousLinearMap.comp
    (L.comp (T.move A 0).toLinearIsometry.toContinuousLinearMap)

theorem back_apply (A : Surface) (L : Op E) (v : E) :
    T.back A L v = T.move 0 A (L (T.move A 0 v)) := rfl

theorem back_mul (A : Surface) (L R : Op E) :
    T.back A (L*R) = T.back A L * T.back A R := by
  ext v
  simp only [back_apply,ContinuousLinearMap.mul_apply,T.undo]

theorem back_injective (A : Surface) : Function.Injective (T.back A) := by
  intro L R h
  ext v
  have hv := congrArg (fun S : Op E => S (T.move 0 A v)) h
  simp only [back_apply,T.undo] at hv
  exact (T.move 0 A).injective hv

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {h : ℝ}
  {x y : X} {P Q : X → ℝ} {l : Cov} {B : Surface → Op E} {k : ℂ}

def channel (A : Surface) (D : Readout Ω E) : Readout Ω E where
  avg := {
    toFun p := T.back A (D.avg p)
    map_add' := by
      intro p q
      ext v
      simp only [back_apply,map_add,ContinuousLinearMap.add_apply]
    map_smul' := by
      intro c p
      ext v
      simp only [back_apply,map_smul,ContinuousLinearMap.smul_apply,
        RingHom.id_apply,← Complex.coe_smul]
    cont := by unfold back; fun_prop }
  one := by
    change T.back A (D.avg 1) = 1
    rw [D.one]; ext v
    simp [back_apply]
  self p := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    change ⟪T.back A (D.avg p) v,w⟫_ℂ = ⟪v,T.back A (D.avg p) w⟫_ℂ
    rw [← (T.move A 0).inner_map_map (T.back A (D.avg p) v) w,
      ← (T.move A 0).inner_map_map v (T.back A (D.avg p) w),back_apply,back_apply,T.undo,T.undo]
    exact (D.self p).isSymmetric _ _
  pos p hp v := by
    change 0 ≤ (⟪v,T.back A (D.avg p) v⟫_ℂ).re
    rw [← (T.move A 0).inner_map_map v (T.back A (D.avg p) v),back_apply,T.undo]
    exact D.pos p hp _

/-- Coinciding events have intertwined readings, even on different surfaces.
No continuity of M or T is part of this condition. -/
def Coherent (U : Set Surface) (M : Surface → X → Readout Ω E) : Prop :=
  ∀ A ∈ U, ∀ G ∈ U, ∀ x y, A x = G y → ∀ p v,
    T.move A G ((M G y).avg p v) = (M A x).avg p (T.move A G v)

open Classical in
/-- Pick any representative at events reached by the patch. Values elsewhere
are irrelevant and can be filled by one fixed readout. -/
def event (U : Set Surface) (M : Surface → X → Readout Ω E) (e : V) : Readout Ω E :=
  if h : ∃ b : Surface × X, b.1 ∈ U ∧ b.1 b.2 = e then
    T.channel h.choose.1 (M h.choose.1 h.choose.2)
  else M 0 0

variable {T}

theorem event_eq (hc : T.Coherent U M) (ha : A ∈ U) (x : X) (p : C(Ω,ℝ)) :
    (T.event U M (A x)).avg p = T.back A ((M A x).avg p) := by
  have h : ∃ b : Surface × X, b.1 ∈ U ∧ b.1 b.2 = A x := ⟨(A,x),ha,rfl⟩
  rw [event,dif_pos h]
  ext v
  change T.move 0 h.choose.1 ((M h.choose.1 h.choose.2).avg p (T.move h.choose.1 0 v)) = _
  rw [← T.cocycle 0 A h.choose.1,hc A ha h.choose.1 h.choose_spec.1 x h.choose.2
    h.choose_spec.2.symm,T.cocycle,back_apply]

theorem event_apply (hc : T.Coherent U M) (ha : A ∈ U) (x : X) (p : C(Ω,ℝ)) (v : E) :
    (T.event U M (A x)).avg p v = T.move 0 A ((M A x).avg p (T.move A 0 v)) := by
  rw [event_eq hc ha,back_apply]

theorem event_sharp_iff (hc : T.Coherent U M) (ha : A ∈ U) (x : X) (p : C(Ω,ℝ)) :
    p ∈ (T.event U M (A x)).sharp ↔ p ∈ (M A x).sharp := by
  rw [Readout.mem_sharp_iff,Readout.mem_sharp_iff,event_eq hc ha,event_eq hc ha,
    ← T.back_mul,(T.back_injective A).eq_iff]

theorem event_commute_iff (hc : T.Coherent U M) (ha : A ∈ U) (x y : X) (p q : C(Ω,ℝ)) :
    Commute ((T.event U M (A x)).avg p) ((T.event U M (A y)).avg q) ↔
      Commute ((M A x).avg p) ((M A y).avg q) := by
  rw [event_eq hc ha,event_eq hc ha]
  unfold Commute SemiconjBy
  rw [← T.back_mul,← T.back_mul,(T.back_injective A).eq_iff]

#print axioms channel
#print axioms event_apply
#print axioms event_sharp_iff
#print axioms event_commute_iff
end Transport
end ADM.Slice.Trivialize
