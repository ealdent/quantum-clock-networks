import TwoNormal

/-! # Consequences of the normal equations after the kinetic term is null -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (halfK halfH generator subleading)
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1170000

variable {u : Interaction} (r : Independent u) (Λ : ℝ) (N : R) (p : Test u)

def kinetic (N : R) (p : Test u) : Test u := ⟨halfK N p.val,ideal_le _ (kinetic_ideal N p)⟩

theorem split_normal : normalOp r Λ N p =
    kinetic N p + (Weight.insert (low _ (Half.subleading_low N)) p +
      (Weight.insert (matter u N) p + ((2*Λ:ℝ):ℂ) • Weight.insert (geometry u N) p)) := by
  have e : (normalOp r Λ N p).val = halfH u Λ N p.val := rfl
  apply Subtype.ext
  rw [e,Half.halfH_base,LinearMap.add_apply,← waveMul_atom,split_atom]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,waveMul_apply,insert_val,mult_apply,atom_apply,kinetic]
  ring

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (J : Test u →ₗ[ℂ] E)

def Normal : Prop := ∀ f q, J (normalOp r Λ f q) = 0

def Balance (c : ℝ) : Prop := ∀ f q,
    J (Weight.insert (matter u f) q) = (c:ℂ) • J (Weight.insert (geometry u f) q)

variable {J}

theorem balance_iff (hd : Drops J) : Normal r Λ J ↔ Balance J (-(2*Λ)) := by
  have e (f : R) (q : Test u) :
      J (normalOp r Λ f q) =
      J (Weight.insert (matter u f) q) + ((2*Λ:ℝ):ℂ) • J (Weight.insert (geometry u f) q) := by
    have h : J (kinetic f q) = 0 := hd.annihilates (kinetic_ideal f q)
    rw [split_normal,map_add,h,zero_add,map_add,hd (Half.subleading_low f),zero_add,
      map_add,map_smul]
  simp only [Normal,Balance,e,Complex.ofReal_neg,neg_smul,eq_neg_iff_add_eq_zero]

theorem Balance.after {c : ℝ} (h : Balance J c) {a : L} (ha : Admits u a) :
    Balance (J.comp (Weight.insert ha)) c := by
  intro f q
  rw [LinearMap.comp_apply,LinearMap.comp_apply,insert_comm ha,insert_comm ha (geometry _ _)]
  exact h f _

#print axioms split_normal
#print axioms balance_iff
#print axioms Balance.after
end ADM.Quantum.Two
