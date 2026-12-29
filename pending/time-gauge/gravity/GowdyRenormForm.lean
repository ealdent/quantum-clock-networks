import GowdyUVBound

/-!
# Quadratic forms on a single real Gowdy oscillator

For [Q,P] = i use xx Q² + sym (QP + PQ) + pp P². The vacuum
coefficient is the half trace. The coefficient multiplying two creation
operators is pair. These are algebraic definitions of the coefficients.
The initial variables Q and P are both normalized by the mode frequency.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open UV (Step scaled)
set_option maxHeartbeats 880000

structure Form where
  xx : ℝ
  sym : ℝ
  pp : ℝ

namespace Form

def eval (F : Form) (Q P : ℝ) := F.xx * Q^2 + 2 * F.sym * Q * P + F.pp * P^2

def mean (F : Form) := (F.xx + F.pp) / 2

def pair (F : Form) : ℂ := ⟨(F.xx - F.pp)/2,F.sym⟩

def det (F : Form) := F.xx * F.pp - F.sym^2

def integral (F : ℝ → Form) (a b : ℝ) : Form :=
  ⟨∫ t in a..b, (F t).xx, ∫ t in a..b, (F t).sym, ∫ t in a..b, (F t).pp⟩

theorem pair_sq (F : Form) : ‖F.pair‖^2 = F.mean^2 - F.det := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [pair,mean,det]
  ring

theorem pair_parts (F : Form) :
    F.xx = F.mean + F.pair.re ∧ F.sym = F.pair.im ∧ F.pp = F.mean - F.pair.re := by
  simp only [mean,pair]
  constructor
  · ring
  · exact ⟨trivial,by ring⟩

end Form

/-- x = aQ + bP, r = cQ + dP. The unscaled momentum induces
the shear r ↦ r − x/(2kt) before taking the oscillator energy. -/
def quadratic (k t : ℝ) (M : Step) : Form where
  xx := k/2 * ((M.c - M.a/(2*k*t))^2 + M.a^2)
  sym := k/2 * ((M.c - M.a/(2*k*t)) * (M.d - M.b/(2*k*t)) + M.a*M.b)
  pp := k/2 * ((M.d - M.b/(2*k*t))^2 + M.b^2)

def raw (k s t : ℝ) : Form := quadratic k t (scaled k s t)

def counter (k t : ℝ) := k/2 + 1/(16*k*t^2)

def integrated (k s a b : ℝ) : Form := Form.integral (raw k s) a b

def integratedCounter (k a b : ℝ) := ∫ t in a..b, counter k t

theorem quadratic_eval (k t : ℝ) (M : Step) (Q P : ℝ) :
    (quadratic k t M).eval Q P =
      k/2 * ((M.bot Q P - M.top Q P/(2*k*t))^2 + (M.top Q P)^2) := by
  simp only [quadratic,Form.eval,Step.top,Step.bot,div_eq_mul_inv]
  ring

theorem raw_eval (k s t Q P : ℝ) :
    (raw k s t).eval Q P =
      k/2 * (((scaled k s t).bot Q P - (scaled k s t).top Q P/(2*k*t))^2 +
      ((scaled k s t).top Q P)^2) :=
  quadratic_eval _ _ _ _ _

theorem quadratic_det (k t : ℝ) (M : Step) :
    (quadratic k t M).det = k^2/4 * M.det^2 := by
  simp only [quadratic,Form.det,Step.det,div_eq_mul_inv]
  ring

variable {k s t : ℝ}

theorem raw_det (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    (raw k s t).det = k^2/4 := by
  rw [raw,quadratic_det,UV.scaled_det hk hs ht,one_pow,mul_one]

theorem raw_pair_sq (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    ‖(raw k s t).pair‖^2 =
      ((raw k s t).mean - k/2) * ((raw k s t).mean + k/2) := by
  rw [Form.pair_sq,raw_det hk hs ht]
  ring

#print axioms Form.pair_sq
#print axioms Form.pair_parts
#print axioms quadratic_eval
#print axioms raw_eval
#print axioms quadratic_det
#print axioms raw_det
#print axioms raw_pair_sq
end ADM.Gowdy.Renorm
