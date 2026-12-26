import Formal.ClockInterveneCoherent

/-! The same nonmeasuring clock operation can replace the sharp read on
the excited stationary packet too. A conserving phase on the two question
coordinates supplies the correction, with no outcome register. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillGround StillModel StillModel.Site Complex Finset
open scoped ComplexConjugate

def adjust : Vector →ₗ[ℂ] Vector where
  toFun f := (1/2 : ℂ) • (f - spin X₁ f + spin X₂ f + spin X₁ (spin X₂ f))
  map_add' u v := by funext x; simp [spin,S]; ring
  map_smul' z v := by funext x; simp [spin,S]; ring

theorem adj_eq (f : Vector) : adjust f =
    (1/2 : ℂ) • (f - spin X₁ f + spin X₂ f + spin X₁ (spin X₂ f)) := rfl

theorem undo_adjust (f : Vector) : adjust (adjust f) = f := by
  have t (g : Vector) : spin X₂ (spin X₁ g) = spin X₁ (spin X₂ g) :=
    flip_commute polynomial _ _ _
  rw [adj_eq f,map_smul,map_add,map_add,map_sub]
  simp only [adj_eq,t,spin_self]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem adjust_herm (f g : Vector) : bracket f (adjust g) = bracket (adjust f) g := by
  rw [← cross g,adj_eq,adj_eq]
  simp only [bracket_scalar,bracket_plus,bracket_minus,map_add,map_sub,map_mul,
    map_div₀,map_one,map_ofNat,cross]
  rw [spin_hermitian hands.2.2.2.1 f g,spin_hermitian hands.2.2.2.2 f g,
    spin_hermitian hands.2.2.2.1 f (spin X₂ g),spin_hermitian hands.2.2.2.2,
    show spin X₂ (spin X₁ f) = spin X₁ (spin X₂ f) from flip_commute polynomial _ _ _]

def adjustGate : Gate where
  op := adjust
  iso f := by
    rw [← ofReal_inj,← mass_eq,← mass_eq,adjust_herm,undo_adjust]
  conserve f := by
    rw [adj_eq,H_scalar,H_add,H_add,H_sub]
    simp only [spin_H hands.2.2.2.1,spin_H hands.2.2.2.2,adj_eq]

theorem adjust_local : Supported (contacts X₁ ∪ contacts X₂) adjust := by
  intro k h z f
  have a := spin_support hands.2.2.2.1 k (fun x => h (mem_union_left _ x))
  have b := spin_support hands.2.2.2.2 k (fun x => h (mem_union_right _ x))
  simp only [adj_eq,a,b]
  funext x
  cases z
  · rfl
  · simp [remote,dial]; ring

def twice := dial X₂ (spot X₁)

theorem sign_two :
    spin X₁ twice = -twice ∧ spin X₂ twice = -twice := by
  constructor
  · rw [twice,other_dial (by decide : X₁ ≠ X₂),own]
    funext x
    simp [dial]
  · rw [twice,spin_dial,other (by decide : X₂ ≠ X₁)]

theorem only_second :
    adjust ground = ground ∧ adjust (spot X₁) = spot X₁ ∧
    adjust (spot X₂) = -spot X₂ ∧ adjust twice = twice := by
  have t (f : Vector) : spin X₁ (-f) = -spin X₁ f := by funext x; simp [spin,S]
  simp only [adj_eq,ground_flip ground_energy,own,t,other (by decide : X₁ ≠ X₂),
    other (by decide : X₂ ≠ X₁),sign_two.1,sign_two.2]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
    ring

theorem coherent_routing :
    secondArm.op (turn K correlated) =
      (1/2 : ℂ) • (ground + spot X₁ - spot X₂ + twice) := by
  have h (f : Vector) : turn K f = halfRoot • (spin K f + dial K f) := rfl
  rw [correlated,map_smul,map_add,h,h,own,other (by decide : K ≠ X₁),
    show dial K (spot K) = ground from dial_self _ _]
  simp only [map_add,map_smul,map_neg,second_g.1,second_g.2,second_first.1,second_first.2]
  rw [← smul_add,smul_smul,← pow_two,half_square]
  unfold twice
  congr 1
  abel

theorem ready_form : (1/2 : ℂ) • (ground + spot X₁ + spot X₂ + twice) = encode ready := by
  funext x
  simp only [Pi.smul_apply,Pi.add_apply,twice,spot,dial,ground,encode,flat,ready,smul_eq_mul]
  cases x X₁ <;> cases x X₂ <;>
    simp [show sign false = 1 by rfl,show sign true = -1 by rfl]
  ring

theorem coherent_perfect :
    adjustGate.op (secondArm.op (turn K correlated)) = encode ready := by
  rw [coherent_routing]
  change adjust _ = _
  rw [map_smul,map_add,map_sub,map_add,only_second.1,only_second.2.1,only_second.2.2.1,
    only_second.2.2.2,sub_neg_eq_add,ready_form]

theorem same_excited_output (i j : Bool) :
    (∑ b, dm ((play i j b).op (branch K b correlated))) =
      dm ((buttons i j).op (adjustGate.op (secondArm.op (turn K correlated)))) := by
  rw [full_output,coherent_perfect,buttons_act]
  rfl

end ClockNetwork.Intervene.Relay
