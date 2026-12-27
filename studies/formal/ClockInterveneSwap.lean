import Formal.ClockInterveneLocal

/-! The clock state can be routed without copying or discarding it. The
other logical label is a spectator, even for superpositions. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillGround StillModel StillModel.Site
variable {p q : Site} {f : Vector}

theorem transfer_vacuum (hp : FreeSite p) (hq : FreeSite q) (h : p ≠ q)
    (a : spin p f = f) (b : spin q f = f) : (exchangeSites hp hq h).op f = f := by
  change mixPair p q (1/2) (1/2) (1/2) f = f
  rw [mixPair,b,a]
  funext x
  simp
  ring

theorem transfer_one (hp : FreeSite p) (hq : FreeSite q) (h : p ≠ q)
    (a : spin p f = f) (b : spin q f = f) :
    (exchangeSites hp hq h).op (dial p f) = dial q f := by
  have s : spin q (dial p f) = dial p f := by rw [other_dial h.symm,b]
  have t : spin p (dial p f) = -(dial p f) := by rw [spin_dial,a]
  have m : zz p q (dial p f) = dial q f := by
    funext x
    simp only [zz,dial]
    cases x p <;> cases x q <;> simp [sign]
  have n : zz p q (-dial p f) = -dial q f := by
    rw [← m]
    funext x
    simp [zz,dial]
  change mixPair p q (1/2) (1/2) (1/2) (dial p f) = dial q f
  rw [mixPair,s,t,m,n]
  funext x
  simp
  ring

def secondArm := (exchangeSites hands.1 hands.2.2.1 (by decide)).thenDo
  (exchangeSites hands.2.2.1 hands.2.2.2.2 (by decide))

theorem along_second (a : spin K f = f) (b : spin B f = f) (c : spin X₂ f = f) :
    secondArm.op f = f ∧ secondArm.op (dial K f) = dial X₂ f := by
  simp only [secondArm,Gate.thenDo,LinearMap.comp_apply]
  rw [transfer_vacuum _ _ _ a b,transfer_vacuum _ _ _ b c,
    transfer_one _ _ _ a b,transfer_one _ _ _ b c]
  exact ⟨rfl,rfl⟩

theorem second_g :
    secondArm.op ground = ground ∧ secondArm.op (spot K) = spot X₂ :=
  along_second (ground_flip ground_energy _) (ground_flip ground_energy _)
    (ground_flip ground_energy _)

theorem second_first :
    secondArm.op (spot X₁) = spot X₁ ∧
      secondArm.op (dial K (spot X₁)) = dial X₂ (spot X₁) :=
  along_second (other (by decide)) (other (by decide)) (other (by decide))

/-- One excitation shared by the physical clock K and the first question site. -/
def correlated := halfRoot • (spot X₁ + spot K)

theorem tied_form : encode tied = halfRoot • (spot X₁ + spot X₂) := by
  funext x
  simp only [encode,spot,dial,ground,flat,tied,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  cases x X₁ <;> cases x X₂ <;> simp [show sign false = 1 by rfl,show sign true = -1 by rfl] <;> ring

theorem routed : secondArm.op correlated = encode tied := by
  rw [correlated,map_smul,map_add,second_first.1,second_g.2,tied_form]

theorem routed_dial : secondArm.op (dial K correlated) = dial X₂ (encode tied) := by
  have h (p : Site) (f g : Vector) :
      dial p (halfRoot • (f + g)) = halfRoot • (dial p f + dial p g) := by
    funext x
    simp [dial]; ring
  rw [correlated,tied_form,h,h,show dial K (spot K) = ground from dial_self _ _,
    show dial X₂ (spot X₂) = ground from dial_self _ _,map_smul,map_add,
    second_first.2,second_g.1]

theorem clock_to_label (b : Bool) :
    secondArm.op (branch K b correlated) = branch X₂ b (encode tied) := by
  rw [split_read,split_read,map_add,map_smul,map_smul,routed,routed_dial]

end ClockNetwork.Intervene.Relay
