import Formal.ClockInterveneGrid

/-! No matter how many systems a stationary source coordinates, a common shift of the two settings has no effect. The final answer can be processed jointly. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {m : ℕ}

def phase (H K : A → ℝ) (t : ℝ) (q : Question m) (x : A) :=
  t * (q.1.val * H x + q.2.val * K x)

def drive (H K : A → ℝ) (t : ℝ) (q : Question m) (r : Table A) :=
  Pulse.kick (Pulse.wave ∘ phase H K t q) r

theorem valid_drive [Fintype A] {r : Table A} (s : State r) (H K : A → ℝ)
    (t : ℝ) (q : Question m) : State (drive H K t q r) :=
  Pulse.valid (fun _ => Pulse.wave_unit _) s

theorem ratio (a b : ℝ) : Pulse.wave a * conj (Pulse.wave b) = Pulse.wave (a-b) := by
  conv_lhs => lhs; rw [← sub_add_cancel a b,Pulse.wave_add]
  rw [mul_assoc,Pulse.wave_unit,mul_one]

theorem driven (H K : A → ℝ) (t : ℝ) (q : Question m) (r : Table A) (x y : A) :
    drive H K t q r x y =
    Pulse.wave (phase H K t q x - phase H K t q y) * r x y := by
  simp only [drive,Pulse.kick,Function.comp_apply,ratio]

def amount (t : ℝ) (q w : Question m) := t * ((q.1.val : ℝ) - w.1.val)

theorem shifted (H K : A → ℝ) (t : ℝ) {q w : Question m}
    (d : difference q = difference w) (x : A) :
    phase H K t q x = phase H K t w x + amount t q w * (H x + K x) := by
  have g : (q.1.val : ℝ) + w.2.val = w.1.val + (q.2.val : ℝ) := by
    exact_mod_cast same_difference.mp d
  have z : (q.2.val : ℝ) = q.1.val - (w.1.val : ℝ) + w.2.val := by linarith
  rw [phase,phase,amount,z]
  ring

theorem multiplier (H K : A → ℝ) (t : ℝ) {q w : Question m}
    (d : difference q = difference w) (r : Table A) (x y : A) :
    drive H K t q r x y =
    Pulse.wave (amount t q w * ((H x + K x) - (H y + K y))) * drive H K t w r x y := by
  rw [driven,driven,shifted H K t d,shifted H K t d,← mul_assoc,← Pulse.wave_add]
  congr 2
  ring

/-- Only the sum of the two local generators has to leave the handoff fixed. -/
theorem blind (H K : A → ℝ) (t : ℝ) {q w : Question m}
    (d : difference q = difference w) {r : Table A}
    (s : Invariant (fun x => H x + K x) r) :
    drive H K t q r = drive H K t w r := by
  funext x y
  by_cases h : H x + K x = H y + K y
  · rw [multiplier H K t d,h,sub_self,mul_zero]
    simp [Pulse.wave]
  rw [driven,driven,s x y h,mul_zero,mul_zero]

/-- The source may even receive coordinated processing of the whole batch.
The only route from either setting into the fixed response is through its drive. -/
theorem stationary_cap [Fintype B] (model : Question m → B → ℝ)
    (H K : A → ℝ) (t : ℝ) {r : Table A} (s : Invariant (fun x => H x + K x) r)
    (response : Table A → B → ℝ)
    (p : ∀ q : Question m, Prob (response (drive H K t q r))) :
    score difference model (fun q => response (drive H K t q r)) ≤ ceiling m := by
  apply bounded _ _ p
  exact fun _ _ d => congrArg response (blind H K t d s)
end Decision

end ClockNetwork.Intervene.Visibility
