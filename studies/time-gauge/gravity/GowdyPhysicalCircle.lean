import GowdyPhysicalFixed

/-! # A faithful continuous action of the spatial circle

One displacement of the first cosine oscillator detects every
nonidentity translation. Thus the residual condition is proper. -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl Position₂ UV Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000

abbrev Circle := AddCircle (2*Real.pi)

def action : Circle → Op Sector := shift_periodic.lift

theorem action_coe (δ : ℝ) : action (δ : Circle) = shift δ := shift_periodic.lift_coe _

theorem action_zero (x : Sector) : action 0 x = x := shift_zero x

theorem action_add (a b : Circle) (x : Sector) : action (a+b) x = action a (action b x) := by
  induction a using QuotientAddGroup.induction_on with
  | _ δ =>
    induction b using QuotientAddGroup.induction_on with
    | _ ε => exact shift_add δ ε x

theorem action_continuous (x : Sector) : Continuous (fun a : Circle => action a x) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact shift_continuous x

theorem action_joint : Continuous (fun z : Circle × Sector => action z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact joint_limit (U := fun u : Circle × Sector => action u.1) (V := action z.1)
    (x := fun u => u.2) (((action_continuous z.2).comp continuous_fst).tendsto z)
    (continuous_snd.tendsto z)

theorem mem_fixed_circle (x : Sector) : x ∈ fixed ↔ ∀ a : Circle, action a x = x := by
  constructor
  · intro hx a
    induction a using QuotientAddGroup.induction_on with
    | _ δ => exact hx δ
  · exact fun hx δ => hx (δ : Circle)

def Local (i : ℕ) (z : Label) : Op Sector := site Position₂.h i (W₂ z)

theorem rotate_local (θ : ℕ → ℝ) (i : ℕ) (z : Label) (x : Sector) :
    rotate θ (Local i z x) = Local i (Label.rot (θ i) z) (rotate θ x) :=
  implement_site _ _ (rotation_restricted θ) i _ _ (R_W₂ (θ i) z) x

theorem local_vacuum (i : ℕ) (z : Label) :
    Local i z vacuumKet = slot (reference Position₂.h) i (coherent z) := by
  have he : slot (reference Position₂.h) i vacuum₂ = vacuumKet := slot_self _ _
  rw [Local,← he,site_slot,W₂_vacuum]

theorem local_injective (i : ℕ) : Function.Injective (fun z => Local i z vacuumKet) := by
  have hn (v : H₂) : ‖slot (reference Position₂.h) i v‖ = ‖v‖ := by
    rw [slot_apply,norm_fill,show fill (reference Position₂.h) i Position₂.h.val =
      reference Position₂.h from fill_self _ _,reference_norm,one_mul]
  intro z w hz
  dsimp only at hz
  apply coherent_injective
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hn,map_sub,← local_vacuum,← local_vacuum,hz,sub_self,norm_zero]

def probe : Sector := Local 0 ⟨1,0,0,0⟩ vacuumKet

theorem shift_probe (δ : ℝ) (he : shift δ probe = probe) : Real.cos δ = 1 := by
  rw [shift,probe,rotate_local,rotate_vacuum] at he
  have hx := congrArg Label.q (local_injective 0 he)
  simpa [Label.rot,angles,freq] using hx

theorem action_faithful (a : Circle) (he : action a probe = probe) : a = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | _ δ =>
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff δ).mp (shift_probe δ he)
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by rw [zsmul_eq_mul,hn]⟩

theorem action_injective : Function.Injective action := by
  intro a b hab
  apply sub_eq_zero.mp
  apply action_faithful
  rw [sub_eq_neg_add,action_add,hab,← action_add,neg_add_cancel,action_zero]

theorem fixed_proper : fixed ≠ ⊤ := by
  intro he
  have hp : probe ∈ fixed := he.symm ▸ Submodule.mem_top
  have ht := shift_probe Real.pi (hp Real.pi)
  rw [Real.cos_pi] at ht
  norm_num at ht

#print axioms action_joint
#print axioms action_injective
#print axioms fixed_proper
end ADM.Gowdy.Physical
