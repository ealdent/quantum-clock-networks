import Formal.ClockStillAudit
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum

/-! The bet alone, on every specimen, without either question or answer
register. Direct Born probabilities in the physical readout bases. -/
noncomputable section
namespace ClockNetwork.StillBet
open StillGround

inductive Site where
  | D | B | Q | K | W
  deriving DecidableEq, Fintype
open Site

abbrev Bits := Cube Site

def guard : Site → Bits → Bool
  | D, x => !x W
  | _, _ => true

def φ (x : Bits) := (x D && x B) ^^ (x D && x K && !x Q && x W)

def rule : Site → Bits → Bool
  | D, x => x B
  | B, x => x D
  | Q, x => x D && x K && x W
  | K, x => x D && !x Q && x W
  | W, x => x D && x K && !x Q

def sites : Site → Finset Site
  | D => {D,B,W}
  | B => {D,B}
  | Q | K | W => {D,Q,K,W}

theorem local_rule (i : Site) (x y : Bits) (h : ∀ j ∈ sites i, x j = y j) :
    i ∈ sites i ∧ (sites i).card ≤ 4 ∧
    guard i x = guard i y ∧ rule i x = rule i y := by
  cases i <;> simp [sites] at h <;> simp [guard, rule, h, sites]

theorem difference (i : Site) (x : Bits) (e : guard i x = true) :
    (φ x ^^ φ (StillGround.flip i x)) = rule i x := by
  cases i <;> simp [φ, guard, rule, StillGround.flip] at *
  · rw [e]
    cases x D <;> cases x B <;> cases x K <;> cases x Q <;> rfl
  all_goals cases x D <;> cases x B <;> cases x K <;> cases x Q <;> cases x W <;> rfl

theorem stable : Stable guard := by intro i x; cases i <;> rfl

theorem connected : Connected guard := by
  apply connected_base guard D rfl
  intro i hi x
  cases i <;> first | rfl | contradiction

theorem exists_solution : ∃ f : Ket Site, H φ guard f = 0 ∧ mass f = 1 :=
  normalized_ground φ guard stable connected

theorem solution (f : Ket Site) (hf : H φ guard f = 0) (hn : mass f = 1) :
    ∃ a : ℂ, Complex.normSq a = 1/32 ∧ ∀ x, f x = a * sign (φ x) := by
  obtain ⟨a,h⟩ := (kernel_iff φ guard _ stable connected).mp hf
  refine ⟨a, ?_, h⟩
  rw [funext h, signed_mass] at hn
  have card : Fintype.card Site = 5 := by decide
  rw [card] at hn
  norm_num at hn
  linarith

def word (d b q k w : Bool) : Bits
  | D => d
  | B => b
  | Q => q
  | K => k
  | W => w

/-- Charlie's two rows are (4,3)/5 and (3,-4)/5 in the D basis.
Bob and Q use the ordinary basis. K and W will be summed out. -/
def amp (f : Ket Site) (q k w b c : Bool) : ℂ :=
  ((if c then 3 else 4) * f (word false b q k w) +
   (if c then -4 else 3) * f (word true b q k w))/5

def weight (b c t : Bool) : ℝ :=
  ((if c then 3 else 4) + (if c then -4 else 3) * (if b ^^ t then -1 else 1))/5

theorem amplitude (a : ℂ) (q k w b c : Bool) :
    amp (fun x => a * sign (φ x)) q k w b c =
    a * (weight b c (k && !q && w) : ℂ) := by
  simp only [amp, φ, word, Bool.false_and, Bool.true_and, Bool.false_xor, sign, weight]
  generalize (b ^^ (k && !q && w)) = t
  cases c <;> cases t <;> norm_num <;> ring

def joint (f : Ket Site) (q b c : Bool) : ℝ :=
  ∑ k : Bool, ∑ w : Bool, Complex.normSq (amp f q k w b c)

theorem table (f : Ket Site) (hf : H φ guard f = 0) (hn : mass f = 1) (q b c : Bool) :
    joint f q b c =
      if q then (if b = c then 49/200 else 1/200)
      else (if b = c then 37/200 else 13/200) := by
  obtain ⟨a,ha,h⟩ := solution f hf hn
  rw [funext h]
  simp only [joint, amplitude, map_mul, ha, Complex.normSq_ofReal]
  cases q <;> cases b <;> cases c <;> norm_num [Fintype.sum_bool, weight]

def win (f : Ket Site) :=
  joint f false false true + joint f false true false +
  joint f true false false + joint f true true true

theorem every_trial (f : Ket Site) (hf : H φ guard f = 0) (hn : mass f = 1) :
    (∑ q : Bool, ∑ b : Bool, ∑ c : Bool, joint f q b c) = 1 ∧ win f = 31/50 := by
  norm_num [win, Fintype.sum_bool, table f hf hn]

open StillAudit

theorem signed_test (f : Ket Site) (hf : H φ guard f = 0) (hn : mass f = 1) :
    (∀ x, phase φ Q x = sign (x D && x K && x W)) ∧
    pass φ Q (density f) = 1 ∧ pass φ Q (dephase Q (density f)) = 1/2 := by
  refine ⟨?_, ground_pass φ guard Q f stable (fun _ => rfl) hf hn, discard_pass φ Q f hn⟩
  intro x
  rw [phase, ← sign_xor, difference Q x rfl]
  rfl

end ClockNetwork.StillBet
