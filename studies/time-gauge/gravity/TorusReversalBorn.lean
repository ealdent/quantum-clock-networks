import TorusReversalFock
import TorusGravitonSampleEffects

/-! # Effect reversal and expectation on the physical space -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Osgood.Pair.Sample (Hilbert ev ev_eq)

/-- A real-linear involution on complex-linear operators. -/
def mirror : End →ₗ[ℝ] End where
  toFun F :=
    { toFun := fun x => J (F (J x))
      map_add' := by intro x y; simp only [map_add]
      map_smul' := by
        intro z x
        rw [RingHom.id_apply,J_smul,map_smul,J_smul,starRingEnd_self_apply]
      cont := J.continuous.comp (F.continuous.comp J.continuous) }
  map_add' F G := by
    apply ContinuousLinearMap.ext
    intro x
    exact map_add J (F (J x)) (G (J x))
  map_smul' r F := by
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul J r (F (J x))

theorem mirror_apply (F : End) (x : Hilbert) : mirror F x = J (F (J x)) := rfl

@[simp] theorem mirror_mirror (F : End) : mirror (mirror F) = F := by
  ext x
  simp only [mirror_apply,J_J]

@[simp] theorem mirror_one : mirror 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact J_J x

theorem mirror_add (F G : End) : mirror (F+G) = mirror F + mirror G :=
  map_add mirror _ _

theorem mirror_sum {ι : Type*} (S : Finset ι) (F : ι → End) :
    mirror (∑ i ∈ S, F i) = ∑ i ∈ S, mirror (F i) := map_sum mirror _ _

theorem mirror_smul (z : ℂ) (F : End) : mirror (z • F) = conj z • mirror F := by
  apply ContinuousLinearMap.ext
  intro x
  exact J_smul z (F (J x))

theorem mirror_mul (F G : End) : mirror (F*G) = mirror F * mirror G := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mirror_apply,ContinuousLinearMap.mul_apply,J_J]

theorem inner_mirror (x y : Hilbert) (F : End) :
    ⟪x,mirror F y⟫_ℂ = conj ⟪J x,F (J y)⟫_ℂ := by
  rw [mirror_apply,← J_inner,J_J]

theorem mirror_sa {F : End} (hF : IsSelfAdjoint F) : IsSelfAdjoint (mirror F) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪mirror F x,y⟫_ℂ = ⟪x,mirror F y⟫_ℂ
  rw [inner_mirror,← show ⟪F (J x),J y⟫_ℂ = ⟪J x,F (J y)⟫_ℂ from hF.isSymmetric _ _,
    ← J_inner,J_J,mirror_apply]

theorem ev_mirror (x : Hilbert) (F : End) : ev x (mirror F) = ev (J x) F := by
  rw [ev_eq,ev_eq,inner_mirror,Complex.conj_re]

theorem mirror_positive {F : End} (hF : Osgood.Pair.Sample.Positive F) :
    Osgood.Pair.Sample.Positive (mirror F) := by
  intro x
  rw [ev_mirror]
  exact hF (J x)

theorem mirror_range {F : End} (hF : ∀ x, ev x F ∈ Set.Icc 0 (‖x‖^2)) (x : Hilbert) :
    ev x (mirror F) ∈ Set.Icc 0 (‖x‖^2) := by
  rw [ev_mirror]
  simpa only [LinearIsometryEquiv.norm_map] using hF (J x)

theorem mirror_norm (F : End) : ‖mirror F‖ = ‖F‖ := by
  have h (G : End) : ‖mirror G‖ ≤ ‖G‖ := by
    refine (mirror G).opNorm_le_bound (norm_nonneg G) fun x => ?_
    rw [mirror_apply,LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using G.le_opNorm (J x)
  exact le_antisymm (h _) (by simpa only [mirror_mirror] using h (mirror F))

#print axioms mirror_mirror
#print axioms ev_mirror
#print axioms mirror_sa
#print axioms mirror_sum
#print axioms mirror_norm
end ADM.Quantum.Reversal
