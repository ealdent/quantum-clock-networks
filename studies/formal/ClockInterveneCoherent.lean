import Formal.ClockInterveneCounterexample

/-! A matched intervention with no measurement outcome at all.
This Hadamard is local to the clock neighborhood. Like the sharp
clock read it does not preserve the device Hamiltonian. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

/-- Exchange the roles of the physical Z and the signed X. -/
def turn (p : Site) : Vector →ₗ[ℂ] Vector where
  toFun f := halfRoot • (spin p f + dial p f)
  map_add' u v := by
    funext x
    simp [spin,S,dial]
    ring
  map_smul' z u := by
    funext x
    simp [spin,S,dial]
    ring

theorem dial_own (p : Site) (f : Vector) :
    dial p (spin p f) = -spin p (dial p f) := by rw [spin_dial,neg_neg]

theorem turn_self (p : Site) (f : Vector) : turn p (turn p f) = f := by
  have h : turn p f = halfRoot • (spin p f + dial p f) := rfl
  rw [h,map_smul,map_add]
  change halfRoot • (halfRoot • (spin p (spin p f) + dial p (spin p f)) +
    halfRoot • (spin p (dial p f) + dial p (dial p f))) = _
  rw [spin_self,dial_self,spin_dial]
  funext x
  simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
  linear_combination 2 * f x * half_square

theorem turn_mass {p : Site} (hp : FreeSite p) (f : Vector) :
    StillGround.mass (turn p f) = StillGround.mass f := by
  have h (v : Vector) : bracket f (turn p v) = bracket (turn p f) v := by
    rw [← cross v]
    change bracket f (halfRoot • (spin p v + dial p v)) =
      conj (bracket v (halfRoot • (spin p f + dial p f)))
    rw [bracket_scalar,bracket_scalar,bracket_plus,bracket_plus,spin_hermitian hp,
      dial_hermitian,map_mul,map_add,cross,cross,show conj halfRoot = halfRoot from conj_ofReal _]
  rw [← ofReal_inj,← mass_eq,← mass_eq,← h (turn p f),turn_self]

theorem turn_contact {p : Site} (hp : FreeSite p) :
    Supported (contacts p) (turn p) := by
  intro k e z f
  have ne : p ≠ k := fun t => e (t ▸ (StillModel.size p).1)
  change halfRoot • (spin p (remote k z f) + dial p (remote k z f)) =
    remote k z (halfRoot • (spin p f + dial p f))
  rw [spin_support hp k e]
  funext x
  cases z
  · simp [remote,dial,StillGround.flip,ne]
  · simp [remote,dial]; ring

theorem turn_on_ground : turn K ground = halfRoot • (ground + spot K) := by
  change halfRoot • (spin K ground + dial K ground) = _
  rw [ground_flip ground_energy]
  rfl

theorem turn_cost :
    device (turn K ground) = halfRoot • spot K ∧
    device (turn K ground) ≠ turn K (device ground) := by
  have h : device (turn K ground) = halfRoot • spot K := by
    rw [turn_on_ground,H_scalar,H_add,ground_energy,spot,dial_energy ground_energy hands.1,zero_add]
  refine ⟨h,?_⟩
  rw [h,ground_energy,map_zero]
  intro e
  have a := scale_mass halfRoot (spot K)
  rw [e,half_norm,spot,dial_mass,ground_mass] at a
  norm_num [StillGround.mass] at a

/-- Exact equality of the outgoing vector. No apparatus needs to
register, sample, or erase a binary result in this alternative. -/
theorem coherent_ground : spread.op (turn K ground) = encode best := by
  rw [turn_on_ground,map_smul,map_add,spread_act.1,spread_act.2]
  funext x
  simp only [Pi.smul_apply,Pi.add_apply,spot,dial,ground,encode,flat,best,smul_eq_mul]
  linear_combination (normalizer * sign (polynomial x) *
    (sign (x X₁) + sign (x X₂)) / 2) * half_square

theorem same_ground_output (i j : Bool) :
    (∑ b, dm ((afterRead i j b).op (branch K b ground))) =
      dm ((buttons i j).op (spread.op (turn K ground))) := by
  rw [coherent_ground,buttons_act]
  change _ = dm (trial i j best)
  have h (b : Bool) (x y : Bits) :
      dm ((afterRead i j b).op (branch K b ground)) x y = dm (trial i j best) x y / 2 := by
    rw [implemented]
    simp only [dm,Pi.smul_apply,smul_eq_mul]
    rw [map_mul,mul_mul_mul_comm,Complex.mul_conj,half_norm]
    push_cast
    ring
  funext x y
  rw [Fintype.sum_bool,Pi.add_apply,Pi.add_apply,h,h]
  ring

end ClockNetwork.Intervene.Relay
