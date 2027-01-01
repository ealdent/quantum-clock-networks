import SliceAdmissibleRipple
import SliceAdmissibleActionBase
import SliceSlopeFrame

/-! # A shared class of equivariant, globally spacelike immersions -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

abbrev Deck := Fin 3 → V
def step (i : Fin 3) : X := (2 * Real.pi) • TorusSpace.axis i

def Equivariant (δ : Deck) (A : Surface) : Prop :=
  ∀ i x, A (x + step i) = A x + δ i

/-- Deck translations preserve the common admissible patch. Only the
normal needs to be periodic on that patch for the normal line tests. -/
structure Periodic {Ω : Type} (F : Ω → Frame) (δ : Deck) : Prop where
  patch : ∀ i z, z + (δ i,0) ∈ Multi.common F ↔ z ∈ Multi.common F
  normal : ∀ i z, z ∈ Multi.common F → ∀ ξ, (F ξ).n (z + (δ i,0)) = (F ξ).n z

def U {Ω : Type} (F : Ω → Frame) (δ : Deck) : Set Surface :=
  {A | ContDiff ℝ ∞ A ∧ Equivariant δ A ∧ ∀ p, jet A p ∈ Multi.common F}

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

theorem Equivariant.jet_shift (ha : Equivariant δ A) (i : Fin 3) (x : X) :
    jet A (x + step i) = jet A x + (δ i,0) := by
  have he : (fun y => A (y + step i)) = fun y => A y + δ i := funext (ha i)
  refine Prod.ext (ha i x) ?_
  change fderiv ℝ A (x + step i) = fderiv ℝ A x + 0
  rw [← fderiv_comp_add_right,he,fderiv_add_const,add_zero]

theorem Equivariant.of_change (ha : Equivariant δ A) (hd : periodic (B - A)) :
    Equivariant δ B := by
  intro i x
  have he : B (x + step i) - A (x + step i) = B x - A x := hd i x
  rw [ha i x] at he
  exact (sub_eq_iff_eq_add.mp he).trans (by abel)

theorem mem_of_change (ha : A ∈ U F δ) (hs : ContDiff ℝ ∞ B) (hd : periodic (B - A))
    (hm : ∀ p, jet B p ∈ Multi.common F) : B ∈ U F δ :=
  ⟨hs,ha.2.1.of_change hd,hm⟩

theorem pulse (l : Cov) : ∃ P, Pulse P l ∧ periodic P := by
  let S := fun x : X => fun j => Real.sin (x j)
  have hd : HasFDerivAt S (ContinuousLinearMap.id ℝ X) 0 := by
    apply hasFDerivAt_pi''
    intro j
    simpa only [Pi.zero_apply,Real.cos_zero,one_smul,ContinuousLinearMap.comp_id]
      using (hasFDerivAt_apply (𝕜:=ℝ) j (0:X)).sin
  have hs : ContDiff ℝ ∞ S := by unfold S; fun_prop
  refine ⟨l ∘ S,⟨l.contDiff.comp hs,?_,?_⟩,?_⟩
  · have h0 : S 0 = 0 := by funext j; simp [S]
    rw [Function.comp_apply,h0,map_zero]
  · rw [(l.hasFDerivAt.comp 0 hd).fderiv,ContinuousLinearMap.comp_id]
  · intro i x
    apply congrArg l
    funext j
    by_cases h : i = j
    · simp [S,TorusSpace.axis,h,Real.sin_add_two_pi]
    · simp [S,TorusSpace.axis,h]

/-- A predicate invariant under all three periods is determined by the box. -/
theorem of_box {P : X → Prop} (hp : periodic P) (hb : ∀ x ∈ slopeBox, P x) :
    ∀ x, P x := by
  intro x
  let n := fun j => ⌊x j / (2 * Real.pi)⌋
  let t := ∑ i : Fin 3, n i • step i
  have ht : Function.Periodic P t := by
    unfold t
    rw [Fin.sum_univ_three]
    exact (((hp 0).zsmul (n 0)).add_period ((hp 1).zsmul (n 1))).add_period
      ((hp 2).zsmul (n 2))
  have he (j : Fin 3) : (x-t) j = x j - (n j : ℝ) * (2 * Real.pi) := by
    simp [t,step,Finset.sum_apply,TorusSpace.axis,zsmul_eq_mul]
    exact mul_comm _ _
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [← ht.sub_eq x]
  exact hb _ ⟨fun j => (he j).symm ▸ Int.sub_floor_div_mul_nonneg (x j) hπ,
    fun j => (he j).symm ▸ (Int.sub_floor_div_mul_lt (x j) hπ).le⟩

#print axioms Equivariant.jet_shift
#print axioms mem_of_change
#print axioms pulse
#print axioms of_box
end ADM.Slice.LocalAction.Torus
