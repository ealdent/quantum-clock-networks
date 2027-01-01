import SliceMultiPhysicalQuotient

/-! # Fiber observables and their action on marked-component states -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {h : ℝ}
  {Ψ : ↥(domain (chart F i₀) S E)} {L : Op E}

/-- Block-preserving fiber operators intertwine the constraints off shell. -/
theorem gen_commute (F : ι → Frame) (i₀ : ι) (h : ℝ)
    (hn : Regular S ℝ N) (hb : Regular S X B) (hl : ∀ i, Commute L (P i)) :
    Commute (post (chart F i₀) S L : Module.End ℂ ↥(domain (chart F i₀) S E))
      (gen F i₀ P h hn hb) := by
  apply LinearMap.ext
  intro Ψ
  rw [Module.End.mul_apply,Module.End.mul_apply,gen_apply,map_sum,gen_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold branch
  rw [← post_generator]
  apply Subtype.ext
  funext A
  exact congrArg (fun R : Op E => R ((branch F i₀ E i h hn hb Ψ).val A)) (hl i).eq

theorem Solution.observable (hs : Solution F i₀ P h Ψ) (hl : ∀ i, Commute L (P i)) :
    Solution F i₀ P h (post (chart F i₀) S L Ψ) := by
  intro N B hn hb
  have he := LinearMap.congr_fun (gen_commute F i₀ h hn hb hl).symm.eq Ψ
  rw [Module.End.mul_apply,Module.End.mul_apply,hs hn hb,map_zero] at he
  exact he

/-- If the partition is complete, every fixed bounded fiber operator sends
solutions to solutions. This assertion alone gives no off-shell commutation. -/
theorem Solution.post_all [DecidableEq ι] (hs : Solution F i₀ P h Ψ) (hh : h ≠ 0)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0) (ht : ∑ i, P i = 1)
    (L : Op E) : Solution F i₀ P h (post (chart F i₀) S L Ψ) := by
  apply Solution.of_connected hh
  intro A D hc
  exact congrArg L (hs.connected hh hp ht hc)

omit [Fintype ι] in
theorem sector_commute [DecidableEq ι] (hp : ∀ i j, P i * P j = if i = j then P i else 0)
    (i j : ι) : Commute (P i) (P j) := by
  by_cases he : i = j
  · rw [he]
  change P i * P j = P j * P i
  rw [hp,hp,if_neg he,if_neg (Ne.symm he)]

section Descent
variable (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (S : Finset X) (h : ℝ)
  (A : Surface) (L : Op E)

private def conjugate {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (e : Y ≃ₗ[ℂ] E) (L : Op E) : Module.End ℂ Y :=
  e.symm.toLinearMap.comp (L.toLinearMap.comp e.toLinearMap)

/-- The physical linear endomorphism given by the fiber identification. -/
def onPhysical := conjugate (physical F i₀ P S h A) L

theorem physical_action (q : _) :
    physical F i₀ P S h A (onPhysical F i₀ P S h A L q) = L (physical F i₀ P S h A q) :=
  (physical F i₀ P S h A).apply_symm_apply _

/-- When the actual section obtained by postcomposition solves the
constraints, its class realizes exactly the induced physical action. -/
theorem onPhysical_mk (Ψ : ↥(solutions F i₀ P S h))
    (hΨ : Solution F i₀ P h (post (chart F i₀) S L Ψ.val)) :
    onPhysical F i₀ P S h A L (Submodule.Quotient.mk Ψ) =
      Submodule.Quotient.mk (⟨post (chart F i₀) S L Ψ.val,hΨ⟩ : ↥(solutions F i₀ P S h)) := by
  apply (physical F i₀ P S h A).injective
  rw [physical_action,physical_apply,physical_apply]
  rfl

theorem sector_action [DecidableEq ι] (hp : ∀ i j, P i * P j = if i = j then P i else 0)
    (i : ι) (Ψ : ↥(solutions F i₀ P S h)) :
    onPhysical F i₀ P S h A (P i) (Submodule.Quotient.mk Ψ) =
      Submodule.Quotient.mk (⟨post (chart F i₀) S (P i) Ψ.val,
        Solution.observable (Ψ:=Ψ.val) Ψ.property (sector_commute hp i)⟩ :
          ↥(solutions F i₀ P S h)) :=
  onPhysical_mk F i₀ P S h A (P i) Ψ _

end Descent

#print axioms gen_commute
#print axioms Solution.observable
#print axioms Solution.post_all
#print axioms physical_action
#print axioms sector_action
end ADM.Slice.Multi
