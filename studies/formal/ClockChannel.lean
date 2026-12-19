import Formal.ClockDelivery

/-!
The carrier has an arbitrary finite internal state and may be entangled
with a reference. Clock motion and swaps act identically on every spin
component. The receiver retains the spin on arrival and a vacuum symbol
otherwise. The formula below traces out every clock and all other sites.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Carrier
open Token Relation

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

open scoped ComplexConjugate

variable [Fintype V] [Fintype B] [Nonempty V] {i j : V} (L : Lane V i j) (f : Policy G B)
variable {R S : Type}

/-- Coefficients in the single-carrier basis. The two free labels are the
untouched reference and the moving spin, respectively. -/
def encode (u : R → S → ℂ) (a : R) (s : S) (z : Place G B) :=
  wave L f z * u a s

omit [Nonempty V] in
theorem encode_flat (u : R → S → ℂ) (a : R) (s : S) :
    encode L f u a s = flat L f (level f * u a s) := by
  funext z
  unfold encode wave flat
  split <;> simp

omit [Nonempty V] in
theorem spin_ground (track : Track G) (u : R → S → ℂ) (a : R) (s : S) :
    H L f (encode L f u a s) = 0 := by
  rw [encode_flat]; exact stationary (flat_zero track ..)

theorem encode_mass (track : Track G) (u : R → S → ℂ) (a : R) (s : S) :
    weight (encode L f u a s) = Complex.normSq (u a s) := by
  simp only [encode,weight,Complex.normSq_mul,← sum_mul]
  rw [← weight,unit track,one_mul]

/-- Split the one-particle position basis into the receiver and its
complement. A spin slot is occupied on precisely one side. -/
def splitSpin (u : R → S → ℂ) (a : R) (z : Place G B) : Option S → Option S → ℂ
  | some r, none => if z.2 = j then encode L f u a r z else 0
  | none, some r => if z.2 = j then 0 else encode L f u a r z
  | _, _ => 0

variable [Fintype S]

/-- The receiver's joint density matrix with the reference. The
position in the trace labels all clocks and remaining particle sites. -/
def reduced (u : R → S → ℂ) (a : R) (r : Option S) (c : R) (s : Option S) : ℂ :=
  ∑ z, ∑ e, splitSpin L f u a z r e * conj (splitSpin L f u c z s e)

omit [Nonempty V] [Fintype S] in
theorem product (u : R → S → ℂ) (a c : R) (r s : S) (z : Place G B) :
    encode L f u a r z * conj (encode L f u c s z) =
      Complex.normSq (wave L f z) * (u a r * conj (u c s)) := by
  simp only [encode,map_mul,← Complex.mul_conj]
  ring

omit [Nonempty V] in
theorem success_entry (u : R → S → ℂ) (a c : R) (r s : S) :
    reduced L f u a (some r) c (some s) =
      (success L f : ℂ) * (u a r * conj (u c s)) := by
  rw [reduced,success,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_option]
  by_cases q : z.2 = j
  · simp only [splitSpin,q,if_true,zero_mul,sum_const_zero,add_zero]
    exact product _ _ _ _ _ _ _ _
  simp [splitSpin,q]

theorem vacuum_entry (track : Track G) (u : R → S → ℂ) (a c : R) :
    reduced L f u a none c none =
      ((1 - success L f : ℝ) : ℂ) * ∑ r, u a r * conj (u c r) := by
  rw [reduced,← failure track,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_option]
  by_cases q : z.2 = j
  · simp [splitSpin,q]
  simp only [splitSpin,zero_mul,zero_add,if_neg q,mul_sum]
  exact sum_congr rfl fun _ _ => product _ _ _ _ _ _ _ _

omit [Nonempty V] in
theorem cross_entry (u : R → S → ℂ) (a c : R) (r : S) :
    reduced L f u a (some r) c none = 0 ∧ reduced L f u a none c (some r) = 0 := by
  constructor <;> apply sum_eq_zero <;> intro z _ <;>
    rw [Fintype.sum_option] <;> simp [splitSpin]

/-- The unconditioned channel including its erasure flag. -/
theorem erasure (track : Track G) (u : R → S → ℂ) (a c : R) (r s : Option S) :
    reduced L f u a r c s = match r,s with
      | some p, some q => (success L f : ℂ) * (u a p * conj (u c q))
      | none, none => ((1 - success L f : ℝ) : ℂ) * ∑ p, u a p * conj (u c p)
      | _, _ => 0 := by
  cases r <;> cases s
  · exact vacuum_entry L f track _ _ _
  · exact (cross_entry L f _ _ _ _).2
  · exact (cross_entry L f _ _ _ _).1
  · exact success_entry ..

end ClockNetwork.Carrier
