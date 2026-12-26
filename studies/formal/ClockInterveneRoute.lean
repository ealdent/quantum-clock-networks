import Formal.ClockInterveneRotate

/-! Move one actual clock excitation through the hub B and split it
between the two question sites. The gates are controlled only by their
own prescribed contacts. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

variable {p q : Site}

def spot (p : Site) := dial p ground

theorem own (p : Site) : spin p (spot p) = -spot p := by
  rw [spot,spin_dial,ground_flip ground_energy]

theorem other (h : q ≠ p) : spin q (spot p) = spot p := by
  rw [spot,other_dial h,ground_flip ground_energy]

theorem zz_spot (p q : Site) : zz p q (spot p) = spot q := by
  funext x
  simp only [zz,spot,dial]
  cases x p <;> cases x q <;> simp [sign]

theorem match_ground (hp : FreeSite p) (hq : FreeSite q) (h : p ≠ q)
    (a b c : ℝ) (s : a+b=1) (t : c^2=a*b) :
    (coupler hp hq h a b c s t).op ground = ground := by
  change mixPair p q a b c ground = _
  simp only [mixPair,ground_flip ground_energy,sub_self,smul_zero,add_zero,
    ← add_smul,← ofReal_add,s,ofReal_one,one_smul]

theorem single (hp : FreeSite p) (hq : FreeSite q) (h : p ≠ q)
    (a b c : ℝ) (s : a+b=1) (t : c^2=a*b) :
    (coupler hp hq h a b c s t).op (spot p) =
      ((b:ℂ)-a) • spot p + (2*(c:ℂ)) • spot q := by
  change mixPair p q a b c (spot p) = _
  have k : zz p q (-spot p) = -spot q := by
    rw [← zz_spot p q]
    funext x
    simp [zz,dial]
  rw [mixPair,other h.symm,own,k,zz_spot]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem moved (hp : FreeSite p) (hq : FreeSite q) (h : p ≠ q) :
    (exchangeSites hp hq h).op (spot p) = spot q := by
  rw [exchangeSites,single]
  norm_num

theorem shared (hp : FreeSite p) (hq : FreeSite q) (h : p ≠ q) :
    (halve hp hq h).op (spot p) = halfRoot • (spot p + spot q) := by
  rw [halve,single,smul_add]
  congr 2 <;> unfold halfRoot <;> push_cast <;> ring

def firstArm := (exchangeSites hands.1 hands.2.2.1 (by decide)).thenDo
  (exchangeSites hands.2.2.1 hands.2.2.2.1 (by decide))

def spread := firstArm.thenDo (halve hands.2.2.2.1 hands.2.2.2.2 (by decide))

theorem spread_act :
    spread.op ground = ground ∧
    spread.op (spot K) = halfRoot • (spot X₁ + spot X₂) := by
  constructor
  · simp only [spread,firstArm,Gate.thenDo,LinearMap.comp_apply,exchangeSites,halve,match_ground]
  · simp only [spread,firstArm,Gate.thenDo,LinearMap.comp_apply,moved,shared]

def correct (hp : FreeSite p) (bit : Bool) := if bit then spinGate p hp else Gate.id

theorem feedback (hp : FreeSite p) (bit : Bool) :
    (correct hp bit).op (branch p bit ground) =
      (1/2 : ℂ) • ground + (1/2 : ℂ) • spot p := by
  rw [split_read,map_add,map_smul,map_smul]
  cases bit
  · rfl
  · change (1/2 : ℂ) • spin p ground + (sign true / 2) • spin p (spot p) = _
    rw [ground_flip ground_energy,own]
    rw [show sign true = -1 by rfl, neg_div, neg_smul,smul_neg,neg_neg]

def buttons (i j : Bool) :=
  (correct hands.2.2.2.1 i).thenDo (correct hands.2.2.2.2 j)

theorem buttons_act (i j : Bool) (f : Vector) : (buttons i j).op f = drive i j f := by
  cases i <;> cases j <;> rfl

def best : Labels := fun a b => halfRoot / 2 + (sign a + sign b)/4

theorem optimal_packet (b : Bool) :
    spread.op ((correct hands.1 b).op (branch K b ground)) = halfRoot • encode best := by
  rw [feedback,map_add,map_smul,map_smul,spread_act.1,spread_act.2]
  funext x
  simp only [Pi.smul_apply,Pi.add_apply,spot,dial,ground,encode,flat,best,smul_eq_mul]
  linear_combination -(normalizer * sign (polynomial x) / 2) * half_square

def afterRead (i j b : Bool) := ((correct hands.1 b).thenDo spread).thenDo (buttons i j)

theorem implemented (i j b : Bool) :
    (afterRead i j b).op (branch K b ground) = halfRoot • trial i j best := by
  change (buttons i j).op (spread.op ((correct hands.1 b).op (branch K b ground))) = _
  rw [optimal_packet,map_smul,buttons_act]
  rfl

end ClockNetwork.Intervene.Relay
