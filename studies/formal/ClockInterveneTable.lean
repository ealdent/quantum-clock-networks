import Formal.ClockInterveneCode

/-! Unconditional reports on every input setting. Sum the actual Born
weights for both local question labels, both values of the command Q and
the witness tick K. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillRead StillLimit OrderLink OrderEcho
open Complex Finset

/-- Squared amplitude of either surviving route, before summing any labels. -/
def atom (f : Labels) (a b q k : Bool) : ℝ :=
  normSq (read (encode f) false a b q k false false a false)

theorem atom_size (f : Labels) (a b q k : Bool) :
    atom f a b q k = normSq (f a b) / 8 := by
  unfold atom
  rw [measured, if_pos (by simp), map_mul, map_mul, normalizer_sq]
  norm_num
  ring

/-- These are exactly the two-route Born sums of the nine-site calculation.
The resident controls the signed flips. No conditioning on matching labels. -/
def table (f : Labels) (r s : ℝ) : Law := fun i j y z b c event =>
  let g := push i j f
  ∑ a, ∑ u, ∑ q, ∑ k, StillRead.joint (atom g a u q k) q k r s a u y z b c event

def target (r s : ℝ) := probability (3/4) r s

theorem sum_ticks (f : Labels) (r s : ℝ) (a u y z b c : Bool)
    (ev : Bool × Bool → Bool) :
    (∑ q, ∑ k, StillRead.joint (atom f a u q k) q k r s a u y z b c ev) =
      normSq (f a u) * target r s a u y z b c ev := by
  simp_rw [atom_size, joint_table]
  have h := congrArg (fun P : Law => P a u y z b c ev) (LocalScore.table (1/2) r s)
  norm_num [LocalScore.data, LocalScore.lottery, OrderBound.mix] at h
  unfold target
  rw [← h]
  simp
  ring

theorem table_weights (f : Labels) (r s : ℝ) (i j y z b c : Bool)
    (ev : Bool × Bool → Bool) :
    table f r s i j y z b c ev =
      ∑ a, ∑ u, normSq (push i j f a u) * target r s a u y z b c ev := by
  unfold table
  simp_rw [sum_ticks]

theorem event_weights (f : Labels) (r s : ℝ) (i j y z : Bool) (ev : Event) :
    mass (table f r s) i j y z ev =
      ∑ a, ∑ u, normSq (push i j f a u) * mass (target r s) a u y z ev := by
  simp only [mass,table_weights,mul_add,Finset.sum_add_distrib]

/-- One common ready packet. Its two internal question slots start at
zero, irrespective of the two resident choices. -/
def ready : Labels := fun a b => if a = false ∧ b = false then 1 else 0

theorem ready_size : size ready = 1 := by simp [size,ready]; decide

theorem translation (i j a b : Bool) :
    push i j ready a b = if a = i ∧ b = j then 1 else 0 := by
  cases i <;> cases j <;> cases a <;> cases b <;> rfl

theorem ready_table (r s : ℝ) : table ready r s = target r s := by
  funext i j y z b c ev
  rw [table_weights]
  simp [translation, apply_ite normSq, ite_mul, ite_and]

def trial (i j : Bool) (f : Labels) := drive i j (encode f)

theorem trial_size {f : Labels} (h : size f = 1) (i j : Bool) :
    StillGround.mass (trial i j f) = 1 := by rw [trial,drive_norm,encoded_norm,h]

theorem trial_read (i j : Bool) (f : Labels) (d a u q k b l m w : Bool) :
    read (trial i j f) d a u q k b l m w =
    if b = d ∧ l = (d && u) ∧ m = (!d && a) ∧ w = (d && k && !q) then
      4 * (normalizer * push i j f a u) else 0 := by
  rw [trial,drive_labels,measured]

end ClockNetwork.Intervene.Relay
