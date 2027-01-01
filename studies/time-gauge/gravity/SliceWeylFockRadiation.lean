import SliceWeylFockEnergy
import SliceWeylFockVacuum

/-! # Removing the two zero-frequency spectator oscillators -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (basis_left)
open Particles (ket ket_coeff eval_continuous lower_apply raise_apply)

def HasZero (μ : Occ) := ∃ k ∈ μ, (code.symm k).1 = 0

def radiative : Submodule ℂ H where
  carrier := {v | ∀ μ : Occ, HasZero μ → v μ = 0}
  zero_mem' _ _ := rfl
  add_mem' {v w} hv hw μ h := by change v μ + w μ = 0; rw [hv μ h,hw μ h,add_zero]
  smul_mem' z v hv μ h := by change z • v μ = 0; rw [hv μ h,smul_zero]

theorem radiative_closed : IsClosed (radiative : Set H) := by
  change IsClosed {v : H | ∀ μ : Occ, HasZero μ → v μ = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun μ => isClosed_iInter fun _ =>
    isClosed_eq (eval_continuous μ) continuous_const

instance radiative_complete : CompleteSpace radiative := radiative_closed.completeSpace_coe

abbrev Space := ↥radiative
abbrev incl : Space →ₗᵢ[ℂ] H := radiative.subtypeₗᵢ
def core : Submodule ℂ Space := Particles.domain.comap incl.toLinearMap
abbrev Core := ↥core
abbrev embed : Core →ₗᵢ[ℂ] Space := core.subtypeₗᵢ
def vector (x : Core) : D := ⟨incl (embed x),x.property⟩

theorem vector_inj : Function.Injective vector := fun _ _ he =>
  embed.injective (incl.injective (congrArg j he))

theorem ket_mem {μ : Occ} (hm : ¬HasZero μ) : j (ket μ) ∈ radiative := by
  intro ν hn
  rw [j,ket_coeff,if_neg (show ν ≠ μ from fun h => hm (h ▸ hn))]

def ground : Core := ⟨⟨j vacuum,ket_mem (by simp [HasZero])⟩,vacuum.property⟩

theorem ground_norm : ‖embed ground‖ = 1 := vacuum_norm

theorem core_dense : DenseRange embed := by
  have ho : coreᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    apply incl.injective
    rw [map_zero]
    apply lp.ext
    funext μ
    by_cases hm : HasZero μ
    · exact v.property μ hm
    exact (basis_left μ (incl v)).symm.trans ((core.mem_orthogonal v).mp hv
      ⟨j (ket μ),ket_mem hm⟩ (ket μ).property)
  intro v
  rw [show range embed = (core : Set Space) from Subtype.range_val,
    ← Submodule.topologicalClosure_coe,← core.orthogonal_orthogonal_eq_closure,
    ho,Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem rotation_mem (φ : Occ → ℝ) {v : H} (hv : v ∈ radiative) :
    Particles.rot φ v ∈ radiative := by
  intro μ hm
  rw [Particles.rot_apply,hv μ hm,mul_zero]

theorem field_mem {a : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2))
    (h0 : ∀ i, a (0,i) = 0) {v : D} (hv : j v ∈ radiative) :
    j (field a ha v) ∈ radiative := by
  refine radiative_closed.mem_of_tendsto (Particles.field_limit (reindex_sum ha) v)
    (Eventually.of_forall fun s => ?_)
  rw [Particles.trunc_apply]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : (code.symm k).1 = 0
  · have hz : reindex a k = 0 := by
      change a ((code.symm k).1,(code.symm k).2) = 0
      rw [hk,h0]
    rw [Particles.term,hz,map_zero,zero_smul,zero_smul,zero_add]
    exact radiative.zero_mem
  apply radiative.add_mem
  · apply radiative.smul_mem
    rintro μ ⟨l,hl,hl0⟩
    have hne : l ≠ k := by rintro rfl; exact hk hl0
    have hμ : HasZero (μ.erase k) := ⟨l,(Multiset.mem_erase_of_ne hne).mpr hl,hl0⟩
    rw [raise_apply,show Particles.j v (μ.erase k) = 0 from hv _ hμ,mul_zero]
  · apply radiative.smul_mem
    rintro μ ⟨l,hl,hl0⟩
    have hμ : HasZero (k ::ₘ μ) := ⟨l,Multiset.mem_cons_of_mem hl,hl0⟩
    rw [lower_apply,show Particles.j v (k ::ₘ μ) = 0 from hv _ hμ,mul_zero]

/-- The finite-particle domain with no homogeneous quanta is invariant. -/
def radiation (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2))
    (h0 : ∀ i, a (0,i) = 0) : Module.End ℂ Core where
  toFun x := ⟨⟨j (field a ha (vector x)),field_mem ha h0 (v:=vector x) (embed x).property⟩,
    (field a ha (vector x)).property⟩
  map_add' x y := by
    apply vector_inj
    exact map_add (field a ha) (vector x) (vector y)
  map_smul' c x := by
    apply vector_inj
    exact map_smul (field a ha) c (vector x)

variable {a b : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : ∀ i, a (0,i) = 0) (hb0 : ∀ i, b (0,i) = 0)

theorem radiation_apply (x : Core) :
    vector (radiation a ha ha0 x) = field a ha (vector x) := rfl

theorem radiation_sym (x y : Core) :
    ⟪embed (radiation a ha ha0 x),embed y⟫_ℂ =
      ⟪embed x,embed (radiation a ha ha0 y)⟫_ℂ :=
  field_sym ha (vector x) (vector y)

theorem radiation_comm {d : ℂ} (hd : HasSum (fun k => conj (a k)*b k - conj (b k)*a k) d) :
    radiation a ha ha0 * radiation b hb hb0 - radiation b hb hb0 * radiation a ha ha0 =
      d • (1:Module.End ℂ Core) := by
  apply LinearMap.ext
  intro x
  apply vector_inj
  exact DFunLike.congr_fun (field_comm ha hb hd) (vector x)

theorem radiation_two_point :
    ⟪embed ground,embed (radiation a ha ha0 (radiation b hb hb0 ground))⟫_ℂ =
      ∑' k, conj (a k)*b k := vacuum_two_point ha hb

#print axioms core_dense
#print axioms field_mem
#print axioms radiation_sym
#print axioms radiation_comm
#print axioms radiation_two_point
end ADM.Slice.Tidal.Fock
