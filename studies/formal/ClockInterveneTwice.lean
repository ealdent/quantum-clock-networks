import Formal.ClockInterveneMeter

/-! Two uses of the *same* physical clock read suffice from the ground
state, with a conserving transfer between them. This assumes a sequence
of interventions. Nothing here derives that order. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillGround StillModel StillModel.Site Complex Finset

def firstRead (b : Bool) := (correct hands.1 b).thenDo firstArm
def nextRead (b : Bool) := (correct hands.1 b).thenDo secondArm

theorem one_hand (a : Bool) :
    (firstRead a).op (branch K a ground) =
      (1/2 : ℂ) • (ground + spot X₁) := by
  have u : firstArm.op ground = ground := by
    simp only [firstArm,Gate.thenDo,LinearMap.comp_apply,exchangeSites,match_ground]
  have v : firstArm.op (spot K) = spot X₁ := by
    simp only [firstArm,Gate.thenDo,LinearMap.comp_apply,moved]
  change firstArm.op ((correct hands.1 a).op _) = _
  rw [feedback,map_add,map_smul,map_smul,u,v,smul_add]

def partialPacket := (1/2 : ℂ) • (ground + spot X₁)

theorem cleared : spin K partialPacket = partialPacket := by
  have h : spin K partialPacket = (1/2 : ℂ) • (spin K ground + spin K (spot X₁)) := by
    funext x
    simp [partialPacket,spin,S]
    ring
  rw [h,ground_flip ground_energy,other (by decide : K ≠ X₁)]
  rfl

theorem recharge (b : Bool) :
    (correct hands.1 b).op (branch K b partialPacket) =
      (1/2 : ℂ) • (partialPacket + dial K partialPacket) := by
  rw [split_read,map_add,map_smul,map_smul,smul_add]
  cases b
  · rfl
  · change (1/2 : ℂ) • spin K partialPacket +
      (sign true / 2) • spin K (dial K partialPacket) = _
    rw [spin_dial,cleared,show sign true = -1 by rfl,neg_div,neg_smul,smul_neg,neg_neg]

theorem two_hands (a b : Bool) :
    (nextRead b).op (branch K b ((firstRead a).op (branch K a ground))) =
      (1/2 : ℂ) • encode ready := by
  rw [one_hand]
  change secondArm.op ((correct hands.1 b).op (branch K b partialPacket)) = _
  have h : dial K partialPacket = (1/2 : ℂ) • (spot K + dial K (spot X₁)) := by
    funext x
    simp [partialPacket,dial,spot]
    ring
  rw [recharge,h,partialPacket,map_smul,map_add,map_smul,map_smul,map_add,map_add,
    second_g.1,second_g.2,second_first.1,second_first.2,← smul_add,← ready_form]
  rw [← add_assoc, twice]

def twoPlay (a b i j : Bool) := (buttons i j).op ((nextRead b).op
  (branch K b ((firstRead a).op (branch K a ground))))

theorem two_output (a b i j : Bool) :
    twoPlay a b i j = (1/2 : ℂ) • trial i j ready := by
  rw [twoPlay,two_hands,map_smul,buttons_act]
  rfl

theorem each_weight (a b i j : Bool) :
    StillGround.mass (twoPlay a b i j) = 1/4 := by
  rw [two_output,scale_mass,trial_size ready_size,map_div₀,half_div,map_one,mul_one]

theorem two_perfect (i j : Bool) :
    (∑ a, ∑ b, (born (dm (twoPlay a b i j)) (accept i j)).re) = 1 := by
  simp_rw [two_output,scale_born,physical_rate _ _ ready ready_size]
  norm_num [map_div₀,half_div,contrast,ready]

theorem strict_one : oneCeiling < 1 := by
  unfold oneCeiling
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end ClockNetwork.Intervene.Relay
