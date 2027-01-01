import JetStatesKeep
import JetWardOrigin

/-! # The kinetic contractions disappear in the degree −1/4 character -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace Wheeler HJ Half Weight JetWard
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1080000

def selected (z : Q) := keep (-1/4) z

theorem selected_ok (v : Interaction) (z : Q) : Consistent (Allowed v) (selected z) :=
  Consistent.restrict (keep_ok (-1/4) z) fun _ h => h.active

theorem selected_low (z : Q) (f : R) :
    selected z (subleading f) = region.calculus.value z (subleading f) := by
  have e : Eigen (subleading f) (-1/4) := by
    have h := ((pure_const f).mul pure_factor).mul pure_curvature
    convert h.toEigen using 1
    norm_num
  rw [selected,keep_eval e ⟨_,by norm_num,e⟩,if_pos rfl]

theorem selected_high (v : Interaction) (z : Q) (f : R) :
    selected z (generator v f) = 0 := by
  rw [selected,keep_eval (generator_weight v f) (generator_allowed v f).active]
  norm_num

theorem selected_cross {v : Interaction} {a b : L} (ha : Allowed v a) (hb : Allowed v b)
    (z : Q) (f : R) : selected z (halfGamma f a b) = 0 := by
  obtain ⟨c,hc,_,e⟩ := ha.bound
  obtain ⟨d,hd,_,t⟩ := hb.bound
  have h : Active (halfGamma f a b) := (Allowed.active (v:=v) (Or.inl (ha.cross hb f)))
  rw [selected,keep_eval (gamma_weight e t f) h,if_neg (by linarith)]

private theorem silent_operator (v : Interaction) (z : Q)
    (T : Module.End ℂ Wave) (hs : T seed = 0)
    (hc : ∀ a, Allowed v a → ∀ p : Space v, Silent (selected_ok v z) (br T (mult a) p.val)) :
    ∀ p : Space v, Silent (selected_ok v z) (T p.val) := by
  refine Weight.induction (fun p => Silent (selected_ok v z) (T p.val)) ?_ ?_ ?_ ?_
  · change Silent (selected_ok v z) (T seed)
    rw [hs]
    exact ⟨(domain _).zero_mem,map_zero _⟩
  · intro p q h k
    rw [Submodule.coe_add,map_add]
    exact h.add k
  · intro c p h
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact h.smul c
  · intro a ha p hp
    have k : Silent (selected_ok v z) (mult a (T p.val)) :=
      ⟨mult_mem ha hp.mem,by rw [evalAt_mult _ ha hp.mem,hp.value,mul_zero]⟩
    have e := (hc a ha p).add k
    rw [br_apply,sub_add_cancel] at e
    exact e

theorem kinetic (v : Interaction) (z : Q) (f : R) :
    ∀ p : Space v, Silent (selected_ok v z) (halfK f p.val) := by
  apply silent_operator _ _ _ (halfK_seed f)
  intro a ha
  apply silent_operator
  · rw [br_apply,mult_seed,halfK_atom,halfK_seed,map_zero,sub_zero]
  intro b hb p
  rw [halfK_double,LinearMap.smul_apply]
  exact (Silent.of_mult (selected_ok v z) ⟨Or.inl (ha.cross hb f),selected_cross ha hb z f⟩
    p.property).smul _

variable (u : Interaction) (Λ : ℝ)

def sample (z : Q) : Cyclic u Λ →ₗ[ℂ] ℂ :=
  (evalAt (selected_ok (effective u Λ) z)).comp (Submodule.inclusion (cyclic_allowed u Λ))

theorem sample_unit (z : Q) : sample u Λ z (cyclicUnit u Λ) = 1 :=
  evalAt_seed (selected_ok (effective u Λ) z)

theorem sample_normal (z : Q) (f : R) (p : Cyclic u Λ) :
    sample u Λ z (Hcyc u Λ f p) =
    (region.calculus.value z (subleading f):ℂ) * sample u Λ z p := by
  let v := effective u Λ
  let e : Consistent (Allowed v) (selected z) := selected_ok v z
  have hp : p.val ∈ domain (Allowed v) := cyclic_allowed u Λ p.property
  have hl : Allowed v (subleading f) := Or.inl (subleading_low f)
  have hK := kinetic v z f ⟨p.val,hp⟩
  have hG := Silent.of_mult e ⟨generator_allowed v f,selected_high v z f⟩ hp
  have eq : Submodule.inclusion (cyclic_allowed u Λ) (Hcyc u Λ f p) =
      (⟨_,hK.mem⟩ : Space v) + (⟨_,mult_mem hl hp⟩ + ⟨_,hG.mem⟩) := by
    apply Subtype.ext
    change halfH u Λ f p.val =
      halfK f p.val + (mult (subleading f) p.val + mult (generator v f) p.val)
    rw [halfH_base,split_halfU,mult_add,LinearMap.add_apply,LinearMap.add_apply]
  rw [sample,LinearMap.comp_apply,eq,map_add,map_add,hK.value,hG.value,
    zero_add,add_zero,evalAt_mult e hl hp,selected_low]
  rfl

#print axioms selected_low
#print axioms selected_high
#print axioms selected_cross
#print axioms kinetic
#print axioms sample_unit
#print axioms sample_normal
end ADM.Quantum.JetStates
