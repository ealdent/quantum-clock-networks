import Formal.ClockInterveneSwap

/-!
The ground preparation matters. Starting with one shared excitation
already stationary under the *original* Hamiltonian, one sharp measurement
of K suffices to prepare the perfect source. Every further gate conserves
the device energy. Both results are retained at probability one half.
-/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

theorem correlated_eigen : device correlated = correlated := by
  rw [correlated,H_scalar,H_add,spot,spot,dial_energy ground_energy hands.2.2.2.1,
    dial_energy ground_energy hands.1]

theorem correlated_state :
    Stationary (dm correlated) ∧ StillGround.mass correlated = 1 := by
  refine ⟨eigen_stationary (E := 1) (by simp [correlated_eigen]), ?_⟩
  rw [← secondArm.iso,routed,encoded_norm,tied_size]

theorem reset_both (b : Bool) :
    (buttons b b).op (branch X₂ b (encode tied)) =
      (halfRoot * sign b) • encode ready := by
  have h : branch X₂ b (encode tied) =
      (halfRoot * sign b) • encode (push b b ready) := by
    funext x
    simp only [branch,encode,tied,translation,Pi.smul_apply,smul_eq_mul]
    cases b <;> cases x X₁ <;> cases x X₂ <;> simp <;> ring
  rw [h,← drive_labels,map_smul,buttons_act,drive_back]

def prepare (b : Bool) := secondArm.thenDo (buttons b b)

theorem every_arm (b : Bool) :
    (prepare b).op (branch K b correlated) = (halfRoot * sign b) • encode ready := by
  change (buttons b b).op (secondArm.op (branch K b correlated)) = _
  rw [clock_to_label,reset_both]

theorem both_retained (b : Bool) :
    StillGround.mass (branch K b correlated) = 1/2 := by
  rw [← (prepare b).iso, every_arm,scale_mass,encoded_norm,ready_size,
    map_mul,half_norm,signs,mul_one,mul_one]

def play (i j b : Bool) := (prepare b).thenDo (buttons i j)

theorem each_play (i j b : Bool) :
    (play i j b).op (branch K b correlated) = (halfRoot * sign b) • trial i j ready := by
  change (buttons i j).op ((prepare b).op _) = _
  rw [every_arm,map_smul,buttons_act]
  rfl

/-- Equality even at the density-matrix level. The question registers
can remain external to the preparation, and neither clock branch is lost. -/
theorem full_output (i j : Bool) :
    (∑ b, dm ((play i j b).op (branch K b correlated))) = dm (trial i j ready) := by
  funext x y
  have h (b : Bool) :
      dm ((play i j b).op (branch K b correlated)) x y = dm (trial i j ready) x y / 2 := by
    let u := halfRoot * sign b
    have t : u * conj u = 1/2 := by
      rw [Complex.mul_conj]
      simp [u,half_norm,signs]
    rw [each_play]
    simp only [dm,Pi.smul_apply,smul_eq_mul]
    rw [map_mul]
    change u * trial i j ready x * (conj u * conj (trial i j ready y)) = _
    rw [mul_mul_mul_comm,t]
    ring
  rw [Fintype.sum_bool, Pi.add_apply, Pi.add_apply,h,h]
  ring

theorem read_perfect (i j : Bool) :
    (∑ b, StillGround.mass ((play i j b).op (branch K b correlated))) = 1 ∧
    (∑ b, (born (dm ((play i j b).op (branch K b correlated))) (accept i j)).re) = 1 := by
  constructor
  · simp_rw [Gate.iso,both_retained]
    norm_num
  simp_rw [each_play,scale_born,map_mul,signs,half_norm,physical_rate _ _ ready ready_size]
  norm_num [contrast,ready]

theorem initial_fair (i j : Bool) :
    (born (dm correlated) (accept i j)).re = 1/2 := by
  rw [stationary_half correlated_state.1 (dm_trace correlated_state.2)]
  norm_num

theorem not_stationary_after (i j : Bool) :
    ¬ Stationary (∑ b, dm ((play i j b).op (branch K b correlated))) := by
  rw [full_output]
  exact ready_changes i j

end ClockNetwork.Intervene.Relay
