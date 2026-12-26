import Formal.ClockStillChoice
import Formal.ClockLocalScore

/-! Simultaneous statistics with four binary Fourier readouts. The labels
x₁,x₂,q,k are part of the state, not interventions on it. -/
noncomputable section
namespace ClockNetwork.StillRead
open StillGround StillModel StillModel.Site StillChoice OrderLink

def word (d i j q k b a u w : Bool) : Bits
  | D => d
  | B => b
  | X₁ => i
  | X₂ => j
  | A₁ => a
  | A₂ => u
  | Q => q
  | K => k
  | W => w

def chi (a x : Bool) := sign (a && x)

theorem characters (d i j q k b a u w : Bool) :
    sign (polynomial (word d i j q k b a u w)) =
      chi d b * chi (d && j) a * chi (!d && i) u * chi (d && k && !q) w := by
  simp only [polynomial, word, sign_xor, chi]

theorem orthogonal (a b : Bool) :
    ∑ x : Bool, chi a x * chi b x = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [chi, sign]

/-- 1/4 is the product of the four normalization factors. -/
def read (f : Ket Site) (d i j q k b a u w : Bool) : ℂ :=
  (∑ t : Bool, ∑ l : Bool, ∑ m : Bool, ∑ n : Bool,
    chi b t * chi a l * chi u m * chi w n * f (word d i j q k t l m n)) / 4

private theorem separate (b a u w r s t v : Bool) (z : ℂ) :
    (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
      chi b i * chi a j * chi u k * chi w l *
        (z * (chi r i * chi s j * chi t k * chi v l))) =
    z * (∑ l : Bool, chi w l * chi v l) * (∑ k : Bool, chi u k * chi t k) *
      (∑ j : Bool, chi a j * chi s j) * (∑ i : Bool, chi b i * chi r i) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem amplitude (c : Bool → ℂ) (d i j q k b a u w : Bool) :
    read (code c) d i j q k b a u w =
      if b = d ∧ a = (d && j) ∧ u = (!d && i) ∧ w = (d && k && !q) then 4 * c q else 0 := by
  unfold read code
  simp_rw [characters]
  change (∑ t : Bool, ∑ l : Bool, ∑ m : Bool, ∑ n : Bool,
    chi b t * chi a l * chi u m * chi w n *
      (c q * (chi d t * chi (d && j) l * chi (!d && i) m * chi (d && k && !q) n))) / 4 = _
  rw [separate, orthogonal, orthogonal, orthogonal, orthogonal]
  split_ifs <;> first | ring1 | simp_all

theorem ground_mass (f : Ket Site) (hz : energy polynomial enabled f = 0)
    (hn : mass f = 1) :
    ∃ z : ℂ, f = code (fun _ => z) ∧ Complex.normSq (4*z) = 1/32 := by
  obtain ⟨z,hz'⟩ := (zero_energy f).mp hz
  refine ⟨z, funext hz', ?_⟩
  rw [funext hz', signed_mass] at hn
  have n : Fintype.card Site = 9 := by decide
  norm_num [n] at hn
  rw [map_mul]
  norm_num
  linarith

def answers (d i j : Bool) := (d && j, !d && i)
def witness (d q k : Bool) := d && k && !q

/-- The omitted circuit target cannot distinguish two branches whose
lab reports agree at the same recorded questions. -/
theorem reports (d e i j : Bool) :
    (OrderEcho.route d i j).2 = answers d i j ∧
    (OrderEcho.route d i j = OrderEcho.route e i j ↔ answers d i j = answers e i j) := by
  cases i <;> cases j <;> cases d <;> cases e <;> decide

theorem overlap (d e q k : Bool) :
    (if witness d q k = witness e q k then (1:ℝ) else 0) =
      if d = e then 1 else LocalPorts.coherent q k := by
  cases d <;> cases e <;> cases q <;> cases k <;> rfl

/-- Born sum on the two surviving components from amplitude. Here a is
the common squared amplitude, before any conditioning. -/
def joint (a : ℝ) (q k : Bool) (r s : ℝ) : Law := fun i j y z b c f =>
  let term := fun d e =>
    if answers d i j = answers e i j ∧ f (answers d i j) = true then
      (if witness d q k = witness e q k then (1:ℝ) else 0) * a *
      (if y then OrderEcho.effect 0 1 b d e else OrderEcho.effect 1 0 b d e) *
      OrderEcho.effect r (OrderEcho.sign z*s) c d e
    else 0
  term false false + term false true + term true false + term true true

theorem joint_table (a : ℝ) (q k i j y z b c : Bool) (r s : ℝ) (f : Bool × Bool → Bool) :
    joint a q k r s i j y z b c f =
      2*a * OrderEcho.probability (LocalPorts.coherent q k) r s i j y z b c f := by
  cases y <;> simp only [joint, OrderEcho.probability, (reports _ _ _ _).2, (reports _ false _ _).1,
    overlap, mul_add, mul_ite, mul_zero, if_true, Bool.false_eq_true, if_false]
  all_goals
    congr 1
    · congr 1
      · congr 1 <;> split <;> ring
      · split <;> ring
    · split <;> ring

def observed (q k : Bool) (r s : ℝ) : Law := fun i j y z b c f =>
  16 * joint (1/32) q k r s i j y z b c f

theorem conditioned (q k : Bool) (r s : ℝ) :
    observed q k r s = OrderEcho.probability (LocalPorts.coherent q k) r s := by
  funext i j y z b c f
  rw [observed, joint_table]
  ring

theorem all_records (p r s : ℝ) :
    LocalScore.lottery p (LocalScore.lottery (1/2) (observed true false r s) (observed true true r s))
      (LocalScore.lottery (1/2) (observed false false r s) (observed false true r s)) =
      OrderEcho.probability ((1+p)/2) r s := by
  simp_rw [conditioned]
  exact LocalScore.table p r s

/-- Agreement at x₁=x₂=0, y=1, z=0 for a specified pair of records. -/
def same (q k : Bool) :=
  let p := observed q k (7/25) (24/25)
  p false false true false false false (fun _ => true) +
  p false false true false true true (fun _ => true)

theorem pair (q k : Bool) : same q k = LocalEdit.agreement (LocalPorts.coherent q k) := by
  unfold same
  rw [conditioned]
  rfl

def rate (q : Bool) := (same q false + same q true)/2

theorem rates : rate false = 37/50 ∧ rate true = 49/50 := by
  norm_num [rate, pair, LocalEdit.law, LocalPorts.coherent, LocalPorts.output_law]

theorem correct : (1 - rate false + rate true)/2 = 31/50 := by
  rw [rates.1, rates.2]
  norm_num

end ClockNetwork.StillRead
