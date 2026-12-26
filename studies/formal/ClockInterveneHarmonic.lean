import Formal.ClockInterveneFringe

/-! The common quarter-turn isolates one of the two coherences.
Their real parts control the diagonal settings. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

abbrev low : Pair := (false,false)
abbrev high : Pair := (true,true)
abbrev up : Pair := (false,true)
abbrev down : Pair := (true,false)

theorem conjugate_signal {ρ : Table Box} (h : State ρ) (x : Pair) :
    signal ρ (flip x) = conj (signal ρ x) := by
  rw [signal,flip_flip,signal,entry_symm h.gram]

theorem four_terms (ρ : Table Box) (a b : Bool) :
    fringe (set a b ρ) =
      conj (turn a true) * conj (turn b true) * signal ρ low +
      turn a true * turn b true * signal ρ high +
      conj (turn a true) * turn b true * signal ρ up +
      turn a true * conj (turn b true) * signal ρ down := by
  rw [fringe,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,signal,set,slot,phase,map_mul,flip,low,high,up,down,Bool.not_true,Bool.not_false,
    show ∀ i, turn i false = 1 by intro i; simp [turn],map_one,one_mul,mul_one]
  ring

theorem main_gap {ρ : Table Box} (h : State ρ) : gap ρ rate = 2 * (signal ρ low).re := by
  rw [gap,rate_formula (set_state h _ _),rate_formula (set_state h _ _),four_terms,four_terms]
  rw [show signal ρ high = conj (signal ρ low) from conjugate_signal h low]
  simp [turn,sub_eq_add_neg]
  ring

theorem joint_bound {ρ : Table Box} (h : State ρ) : |gap ρ rate| ≤ 1 := by
  rw [main_gap h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have b : ‖signal ρ low‖ ≤ 1/2 := half_state h (by decide : slot low ≠ slot (flip low))
  linarith [abs_re_le_norm (signal ρ low)]

theorem sharp_product_bound {a b : Table Pair} (s : State a) (r : State b) :
    |gap (tensor a b) rate| ≤ 1/2 := by
  rw [main_gap (tensor_state s r),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := mul_le_mul (half_state s (by decide : low ≠ high))
    (half_state r (by decide : high ≠ low)) (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at h
  change 2 * |(a low high * b high low).re| ≤ _
  linarith [abs_re_le_norm (a low high * b high low)]

theorem independent_bound {ρ : Table Box} (h : State ρ) (i : Independent ρ) :
    |gap ρ rate| ≤ 1/2 := by
  rw [← show separate ρ = ρ from i]
  exact sharp_product_bound (left_state h) (right_state h)

/-- All outcomes count. On different settings score by an independent
coin, on equal settings predict agreement for 00 and disagreement for 11. -/
def gain (ρ : Table Box) := (rate (set false false ρ) + 1/2 + 1/2 +
    (1-rate (set true true ρ)))/4

theorem gain_eq (ρ : Table Box) : gain ρ = 1/2 + gap ρ rate / 4 := by
  unfold gain gap
  ring

theorem stationary_gain {ρ : Table Box} (h : Invariant whole ρ) (s : Independent ρ) :
    gain ρ = 1/2 := by
  rw [gain_eq,gap,same_input h s]
  ring

theorem maximum_gain {ρ : Table Box} (h : State ρ) (s : Independent ρ) :
    gain ρ ≤ 5/8 := by
  rw [gain_eq]
  linarith [(abs_le.mp (independent_bound h s)).2]

end ClockNetwork.Intervene.PairTest
