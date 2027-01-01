import SliceMultiPhysicalKernel

/-! # Evaluation and constant representatives of one marked component -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Evaluation
variable (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (S : Finset X) (h : ℝ)

def solutions : Submodule ℂ ↥(domain (chart F i₀) S E) where
  carrier := {Ψ | Solution F i₀ P h Ψ}
  zero_mem' := fun {_ _} _ _ => map_zero _
  add_mem' {x y} hx hy := fun {_ _} hn hb => by rw [map_add,hx hn hb,hy hn hb,add_zero]
  smul_mem' c _ hx := fun {_ _} hn hb => by rw [map_smul,hx hn hb,smul_zero]

def evaluate (A : Surface) : ↥(solutions F i₀ P S h) →ₗ[ℂ] E where
  toFun Ψ := Ψ.val.val A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A single constant representative works for every mark. -/
def representative : E →ₗ[ℂ] ↥(solutions F i₀ P S h) where
  toFun v := ⟨⟨fun _ => v,Test.const _ _ v⟩,Solution.constant F i₀ P S h v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_representative (A : Surface) (v : E) :
    evaluate F i₀ P S h A (representative F i₀ P S h v) = v := rfl

theorem evaluate_onto (A : Surface) : Function.Surjective (evaluate F i₀ P S h A) :=
  fun ψ => ⟨representative F i₀ P S h ψ,rfl⟩

/-- The quotient by zero evaluation at a mark. With a complete partition
and nonzero ℏ the kernel is exactly vanishing on the entire component. -/
def physical (A : Surface) :=
  LinearMap.quotKerEquivOfSurjective (R := ℂ) (M := ↥(solutions F i₀ P S h)) (M₂ := E)
    (evaluate F i₀ P S h A) (evaluate_onto F i₀ P S h A)

theorem physical_apply (A : Surface) (Ψ : ↥(solutions F i₀ P S h)) :
    physical F i₀ P S h A (Submodule.Quotient.mk Ψ) = Ψ.val.val A := rfl

theorem physical_symm (A : Surface) (v : E) :
    (physical F i₀ P S h A).symm v =
      Submodule.Quotient.mk (representative F i₀ P S h v) := by
  apply (physical F i₀ P S h A).injective
  rw [LinearEquiv.apply_symm_apply,physical_apply]
  rfl

end Evaluation

variable {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {S : Finset X} {h : ℝ} {A D : Surface}
  [DecidableEq ι]

theorem evaluate_same (hh : h ≠ 0) (hp : ∀ i j, P i * P j = if i = j then P i else 0)
    (ht : ∑ i, P i = 1) (hc : Connected (chart F i₀) S A D) :
    evaluate F i₀ P S h A = evaluate F i₀ P S h D := by
  apply LinearMap.ext
  intro Ψ
  exact Solution.connected (Ψ:=Ψ.val) Ψ.property hh hp ht hc

theorem null_on_component (hh : h ≠ 0) (hp : ∀ i j, P i * P j = if i = j then P i else 0)
    (ht : ∑ i, P i = 1) (Ψ : ↥(solutions F i₀ P S h)) :
    Ψ ∈ LinearMap.ker (evaluate F i₀ P S h A) ↔
      ∀ D, Connected (chart F i₀) S A D → Ψ.val.val D = 0 := by
  change Ψ.val.val A = 0 ↔ _
  exact ⟨fun he _ hd => (Solution.connected (Ψ:=Ψ.val) Ψ.property hh hp ht hd).symm.trans he,
    fun he => he A (.refl A)⟩

theorem representative_on_component (hh : h ≠ 0)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0)
    (ht : ∑ i, P i = 1) (Ψ : ↥(solutions F i₀ P S h))
    (hc : Connected (chart F i₀) S A D) :
    (representative F i₀ P S h (evaluate F i₀ P S h A Ψ)).val.val D = Ψ.val.val D :=
  Solution.connected (Ψ:=Ψ.val) Ψ.property hh hp ht hc

#print axioms evaluate_onto
#print axioms physical
#print axioms physical_symm
#print axioms evaluate_same
#print axioms null_on_component
#print axioms representative_on_component
end ADM.Slice.Multi
