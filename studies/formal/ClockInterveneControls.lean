import Formal.ClockInterveneQuestion

/-! One fixed interaction per fresh question. In the physical basis each
signed flip touches just its question, the route and the opposite answer.
The two commute and conserve the full guarded Hamiltonian. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Finset
open scoped ComplexConjugate

abbrev device := H polynomial enabled

def pulse (d : Bool) := S polynomial (source d)

theorem pulse_action (d : Bool) (f : Vector) (x : Bits) :
    pulse d f x = sign (if d then x D && x A₁ else !x D && x A₂) *
      f (StillGround.flip (source d) x) := by
  rw [pulse,S,phase,← sign_xor,StillModel.difference _ _ (by cases d <;> rfl)]
  cases d <;> rfl

theorem involutive_pulse (d : Bool) (f : Vector) : pulse d (pulse d f) = f :=
  flip_involutive polynomial (source d) f

theorem simultaneous (f : Vector) : pulse false (pulse true f) = pulse true (pulse false f) :=
  flip_commute polynomial X₁ X₂ f

theorem pulse_linear (d : Bool) (a b : ℂ) (f g : Vector) :
    pulse d (a • f + b • g) = a • pulse d f + b • pulse d g := by
  funext x
  simp only [pulse,S,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

def switchEquiv (i : Site) : Bits ≃ Bits where
  toFun := StillGround.flip i
  invFun := StillGround.flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

theorem signs (t : Bool) : Complex.normSq (sign t) = 1 := by cases t <;> simp [sign]

theorem pulse_unit (d : Bool) (f : Vector) : mass (pulse d f) = mass f := by
  simpa [mass, pulse,S,phase,signs,switchEquiv] using
    Equiv.sum_comp (switchEquiv (source d)) (fun x => Complex.normSq (f x))

theorem fixed_guard (d : Bool) (i : Site) (x : Bits) :
    enabled i (StillGround.flip (source d) x) = enabled i x := by
  cases d <;> cases i <;> rfl

theorem pulse_commutes (d : Bool) (f : Vector) : device (pulse d f) = pulse d (device f) := by
  have h (i : Site) (x : Bits) :
      G polynomial enabled i (pulse d f) x = pulse d (G polynomial enabled i f) x := by
    by_cases e : enabled i x = true
    · simpa only [G,e,fixed_guard,if_true,pulse,S] using
        congrFun (flip_commute polynomial i (source d) f) x
    simp only [G,e,Bool.false_eq_true,if_false,pulse,S,fixed_guard]
  funext x
  change (∑ i, P polynomial enabled i (pulse d f) x) =
    phase polynomial (source d) x * ∑ i, P polynomial enabled i f (StillGround.flip (source d) x)
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [P,h]
  simp only [pulse,S,P]
  ring

def drive (i j : Bool) (f : Vector) :=
  let g := if i then pulse false f else f
  if j then pulse true g else g

theorem drive_commutes (i j : Bool) (f : Vector) :
    device (drive i j f) = drive i j (device f) := by
  cases i <;> cases j <;> simp [drive, pulse_commutes]

theorem drive_norm (i j : Bool) (f : Vector) : mass (drive i j f) = mass f := by
  cases i <;> cases j <;> simp [drive,pulse_unit]

theorem drive_back (i j : Bool) (f : Vector) : drive i j (drive i j f) = f := by
  cases i <;> cases j <;> simp [drive, simultaneous, involutive_pulse]

/-- Any product of these operations is a signed permutation. An initial
stationary density matrix therefore stays stationary for each choice. -/
def act (d : Bool) (ρ : Kernel) : Kernel :=
  fun x y => phase polynomial (source d) x * phase polynomial (source d) y *
    ρ (StillGround.flip (source d) x) (StillGround.flip (source d) y)

theorem scale_device (z : ℂ) (f : Vector) (x : Bits) :
    device (fun a => z * f a) x = z * device f x := by
  simpa using congrFun (H_linear polynomial enabled z 0 f f) x

theorem acted (d : Bool) {ρ : Kernel} (s : Stationary ρ) : Stationary (act d ρ) := by
  intro x y
  let w := phase polynomial (source d)
  let t := StillGround.flip (source d)
  have a : (fun z => act d ρ z y) = fun z => w y * pulse d (fun v => ρ v (t y)) z := by
    funext z
    simp only [act, pulse, S, w, t]
    ring
  have b : act d ρ x = fun z => w x * pulse d (ρ (t x)) z := by
    funext z
    simp only [act, pulse, S, w, t]
    ring
  change device (fun z => act d ρ z y) x - device (act d ρ x) y = 0
  rw [a,b,scale_device,scale_device,pulse_commutes,pulse_commutes]
  change w y * (w x * device (fun v => ρ v (t y)) (t x)) -
    w x * (w y * device (ρ (t x)) (t y)) = 0
  have c : device (fun v => ρ v (t y)) (t x) = device (ρ (t x)) (t y) :=
    sub_eq_zero.mp (s _ _)
  rw [c]
  ring

end ClockNetwork.Intervene.Relay
