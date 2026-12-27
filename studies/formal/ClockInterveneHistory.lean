import Formal.ClockInterveneDynamics

/-! A normalized energy-two stationary history with a three-level clock.
The only intervention on its device is the already permitted pair of
signed flips. This source is independent of both fresh choices. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

def clockEnergy (n : Level) : ℝ := 2 - n.val

def history (i j : Bool) (n m : Level) : Kernel :=
  fun x y => band i j n x * conj (band i j m y)

theorem history_normal (i j : Bool) :
    (∑ n, ∑ x, history i j n n x x) = 1 := by
  simpa [history,mul_conj,StillGround.mass] using
    congrArg Complex.ofReal (bands_normal i j)

theorem history_grounded (i j : Bool) (n : Level) :
    device (band i j n) + (clockEnergy n : ℂ) • band i j n = (2 : ℂ) • band i j n := by
  rw [eigen_band,← add_smul,clockEnergy]
  push_cast
  rw [add_sub_cancel]

theorem common_history (i j : Bool) (n : Level) :
    band i j n = (buttons i j).op (band false false n) := by
  rw [band,band,trial,trial,buttons_act]
  rfl

theorem conj_H (f : Vector) (y : Bits) :
    device (fun z => conj (f z)) y = conj (device f y) := by
  simp only [device,H,map_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold P G S phase
  split <;> simp [map_ofNat]

theorem history_stationary (i j : Bool) : Whole clockEnergy (history i j) := by
  intro n m x y
  change device (fun z => band i j n z * conj (band i j m y)) x -
      device (fun z => band i j n x * conj (band i j m z)) y = _
  rw [show (fun z => band i j n z * conj (band i j m y)) =
    fun z => conj (band i j m y) * band i j n z by funext z; ring,
    scale_device,scale_device (band i j n x) (fun z => conj (band i j m z)),
    conj_H,eigen_band,eigen_band]
  simp [clockEnergy,history]
  ring

/-- The unconditioned device marginal is itself stationary. -/
def marginal (i j : Bool) : Kernel := fun x y => ∑ n, history i j n n x y

theorem marginal_stationary (i j : Bool) : Stationary (marginal i j) := by
  have sumH (f : Level → Vector) (x : Bits) :
      device (fun z => ∑ n, f n z) x = ∑ n, device (f n) x := by
    simp only [Fin.sum_univ_succ]
    change device (f 0 + (f 1 + (f 2 + 0))) x = _
    rw [add_zero,H_add,H_add]
    simp
  intro x y
  change device (fun z => ∑ n, history i j n n z y) x -
    device (fun z => ∑ n, history i j n n x z) y = 0
  rw [sumH (fun n z => history i j n n z y),sumH (fun n => history i j n n x),
    ← sum_sub_distrib]
  refine sum_eq_zero fun n _ => ?_
  change comm (history i j n n) x y = 0
  rw [history_stationary i j,sub_self,zero_mul]

theorem history_chance (i j : Bool) : born (marginal i j) (accept i j) = 1/2 := by
  apply stationary_half (marginal_stationary _ _)
  unfold normalized marginal
  rw [sum_comm,history_normal]

end ClockNetwork.Intervene.Relay
