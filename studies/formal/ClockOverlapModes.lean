import Formal.ClockOverlapDetector

/-! Split the energy into two channels. The cost of the sum is fixed
by the detector. The difference is sensitive to the overlap parity. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset Resident
variable {V : Type}

def avg (f : Wave V) (v : V) := (f (v,false) + f (v,true)) / 2
def diff (f : Wave V) (v : V) := (f (v,false) - f (v,true)) / 2
def minus (f : Wave V) (x : V × Bool) := f x - plus f x

theorem read (f : Wave V) (v : V) (b : Bool) :
    plus f (v,b) = avg f v ∧ minus f (v,b) = sign b * diff f v := by
  cases b <;> constructor <;> simp [minus,plus,avg,diff,exchange] <;> ring

theorem merge (f : Wave V) (v : V) (b : Bool) :
    f (v,b) = avg f v + sign b * diff f v := by
  rw [← (read f v b).1,← (read f v b).2,minus]
  ring

theorem two (x y : ℂ) :
    Complex.normSq (x + y) + Complex.normSq (x - y) =
    2 * Complex.normSq x + 2 * Complex.normSq y := by
  simp [Complex.normSq_apply]
  ring

variable [Fintype V]

theorem channels (f : Wave V) :
    Law.mass (plus f) = 2 * Law.mass (avg f) ∧ Law.mass (minus f) = 2 * Law.mass (diff f) := by
  simp [Law.mass,Fintype.sum_prod_type,(read _ _ _).1,(read _ _ _).2,two_mul,
    sum_add_distrib]

theorem exhaustive (f : Wave V) : Law.mass f = Law.mass (plus f) + Law.mass (minus f) := by
  rw [(channels f).1,(channels f).2]
  simp only [Law.mass,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [merge f v false,merge f v true]
  simpa [sub_eq_add_neg,add_comm] using two (avg f v) (diff f v)

variable (e : V ≃ V) (s : V → Bool)

omit [Fintype V] in
theorem resolved (f : Wave V) (v : V) (b : Bool) :
    delta e s f (v,b) = mismatch e (fun _ => false) (avg f) v + sign b * mismatch e s (diff f) v := by
  rw [delta,join_at,merge f v b,merge f (e v) (b ^^ s v),sign_xor]
  simp only [mismatch,sign_false]
  ring

theorem parts (f : Wave V) : Law.mass (delta e s f) =
    2 * tension e (fun _ => false) (avg f) + 2 * tension e s (diff f) := by
  simp only [tension,Law.mass,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [resolved,resolved]
  simpa [sub_eq_add_neg,add_comm] using
    two (mismatch e (fun _ => false) (avg f) v) (mismatch e s (diff f) v)

def Gap (κ : ℝ) := ∀ u : V → ℂ, κ * Law.mass u ≤ tension e s u

theorem price {κ : ℝ} (k : Gap e s κ) (μ : ℝ) (f : Wave V) :
    μ * Law.mass f + (κ-μ) * Law.mass (minus f) ≤ energy e s μ f := by
  rw [budget,parts,exhaustive f,(channels f).2]
  linarith only [k (diff f),tension_nn e (fun _ => false) (avg f)]

theorem basic (h : Single e) (odd : loop s = -1) [Nonempty V] :
    Gap e s (4 / (Fintype.card V : ℝ)^2) := by
  intro u
  have hv : 0 < Fintype.card V := Fintype.card_pos
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (tension _ _ u)]
  exact gap h odd u

end ClockNetwork.Overlap
