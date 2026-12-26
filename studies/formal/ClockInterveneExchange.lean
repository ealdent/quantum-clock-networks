import Formal.ClockInterveneSharp

/-!
Keep the physical link fixed. A balanced exchange on the two rails admits
perfect parity transfer. On this very link a stationary two-rail density
matrix gives chance performance even with an arbitrary purifying system.
The proof uses an echo, not a restriction on the dimension of that system.
-/

noncomputable section
namespace ClockNetwork.Intervene
open scoped ComplexConjugate
open Complex Finset

variable {D E : Type*} [Fintype D] [Fintype E]

/-- Equality of the reduced states on the two rails. -/
def SameRails (x : Ket D) (y : Ket E) : Prop :=
  ∀ b c, innerPart (x b) (x c) = innerPart (y b) (y c)

theorem same_prob {x : Ket D} {y : Ket E} (h : SameRails x y) : prob x = prob y := by
  have e := h true true
  rw [self_part, self_part, ofReal_inj] at e
  exact e

def mix (a b : ℂ) (x : Ket D) := fun k => a*x true k + b*x false k

theorem mix_formula (a b : ℂ) (x : Ket D) :
    (mass (mix a b x) : ℂ) =
    conj a*a*innerPart (x true) (x true) + conj a*b*innerPart (x true) (x false)
    + conj b*a*innerPart (x false) (x true) + conj b*b*innerPart (x false) (x false) := by
  rw [← self_part]
  simp only [mix, innerPart, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [map_add, map_mul, map_mul]; ring

theorem same_mix {x : Ket D} {y : Ket E} (h : SameRails x y) (a b : ℂ) :
    mass (mix a b x) = mass (mix a b y) := by
  apply ofReal_injective
  rw [mix_formula, mix_formula, h, h, h, h]

/-- Robust echo comparison. d0,d1 allow the unmarked state to change in
two specified tests. η allows an error in the echo measured on that input. -/
theorem echo_bound (T : Contact D D) (x : Ket D) {d0 d1 η : ℝ}
    (plain : |prob (T.run x) - prob x| ≤ d0)
    (again : |prob (T.run (mark (T.run x))) - prob (T.run (mark x))| ≤ d1)
    (echo : |prob (T.run (mark (T.run x))) - prob x| ≤ η) :
    |win T x - 1/2| ≤ (d0+d1+η)/2 := by
  rw [fair_coins, score, abs_le]
  rw [abs_le] at plain again echo
  constructor <;> linarith

def halfRoot : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

theorem half_square : halfRoot ^ 2 = 1/2 := by
  have h : (Real.sqrt 2 / 2 : ℝ)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simpa only [halfRoot, ofReal_pow, ofReal_div, ofReal_one, ofReal_ofNat]
    using congrArg Complex.ofReal h

/-- On the one-excitation sector U = (I + i X)/√2. The extra index is
untouched by this calibrated gate. -/
def exchange (x : Ket D) : Ket D :=
  fun b k => halfRoot * (x b k + I * x (!b) k)

theorem exchange_iso (x y : Ket D) : ip (exchange x) (exchange y) = ip x y := by
  have hc : conj halfRoot = halfRoot := Complex.conj_ofReal _
  simp only [ip, innerPart, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [exchange, Bool.not_true, Bool.not_false, map_mul, map_add, hc, conj_I]
  calc
    _ = halfRoot^2 * (1 - I^2) * (conj (x true k)*y true k +
          conj (x false k)*y false k) := by ring
    _ = _ := by rw [half_square, I_sq]; ring

def splitter (D : Type*) [Fintype D] : Contact D D where
  run := exchange
  iso := exchange_iso
  neg x := by funext b k; simp [exchange]; ring

omit [Fintype D] in
theorem echo (x : Ket D) : exchange (mark (exchange x)) = mark x := by
  have id (u v : ℂ) :
      halfRoot * (halfRoot*(u+I*v) - I*(halfRoot*(v+I*u))) = u := by
    calc
      _ = halfRoot^2*(1-I^2)*u := by ring
      _ = _ := by rw [half_square, I_sq]; ring
  funext b k
  cases b
  · simpa [exchange, mark, commands, sub_eq_add_neg] using id (x false k) (x true k)
  · simp only [exchange, mark, commands, Bool.not_true, Bool.not_false,
      if_true, Bool.false_eq_true, if_false, Pi.neg_apply]
    linear_combination -(id (x true k) (x false k))

omit [Fintype D] in
theorem two_exchanges (x : Ket D) (b : Bool) (k : D) :
    exchange (exchange x) b k = I * x (!b) k := by
  simp only [exchange, Bool.not_not]
  calc
    _ = halfRoot^2*((1+I^2)*x b k + 2*I*x (!b) k) := by ring
    _ = _ := by rw [half_square, I_sq]; ring

theorem marked_mix (x : Ket D) :
    prob (exchange (mark x)) = mass (mix (-halfRoot) (halfRoot*I) x) := by
  unfold prob
  congr 1
  funext k
  simp [exchange, mark, commands, mix]
  ring

/-- Even an entangled environment cannot help if the device performs
this particular exchange tensored with the identity and the local density
is invariant under it. -/
theorem stationary_exchange (x : Ket D) (h : SameRails (exchange x) x) :
    win (splitter D) x = 1/2 := by
  have m := same_mix h (-halfRoot) (halfRoot*I)
  rw [← marked_mix, ← marked_mix, echo, mark, unchanged] at m
  rw [fair_coins, score]
  change (1-prob (exchange x)+prob (exchange (mark x)))/2 = _
  rw [same_prob h, mark, ← m]
  ring

def launch := mark (exchange (pair 0))

theorem launch_normal : Normal launch :=
  marked (output_normal (splitter Unit) _ (pair_normal le_rfl zero_le_one))

theorem launch_rates :
    prob (exchange launch) = 0 ∧ prob (exchange (mark launch)) = 1 := by
  constructor
  · rw [launch, echo, mark, unchanged, pair_prob le_rfl]
  have mm (x : Ket Unit) : mark (mark x) = x := by
    funext b; cases b <;> simp [mark, commands]
  simp [launch, mm, prob, two_exchanges, mass, pair, root]

theorem exchange_perfect :
    Normal launch ∧ prob launch = 1/2 ∧ win (splitter Unit) launch = 1 := by
  obtain ⟨p,q⟩ := launch_rates
  have h := born (splitter Unit) launch launch_normal
  change Compatible _ (prob (exchange launch)) (prob (exchange (mark launch))) at h
  rw [p,q] at h
  refine ⟨launch_normal, perfect_drift h, ?_⟩
  rw [fair_coins]
  change score (prob (exchange launch)) (prob (exchange (mark launch))) = 1
  norm_num [p,q,score]

end ClockNetwork.Intervene
