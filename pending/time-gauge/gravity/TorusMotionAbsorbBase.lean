import TorusMotionGauge
import TorusMotionIdentityTest

/-! # Input estimates and conclusions of the wave-energy absorption argument -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball)
open TorusStaticKin (reduce lap reduce_trace)
open TorusLapse (Cap)
open Real (exp sqrt)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

variable {s c A ε η K : ℝ} {u : Atlas s c} {d : TorusAtlas.State}


/-- All hypotheses are at one point. The low fields are those of the
actual atlas after discarding the nonconstant modes. -/
structure AbsorbData (u : Atlas s c) (d : TorusAtlas.State) (A ε : ℝ) : Prop where
  ball : Ball s u.t d
  time : exp (-d.1) ≤ A
  full : ∀ x, Cap x ((g (u.core d)).q - delta) (1/256000)
  background : ∀ x, Cap x ((g (u.core (low d))).q - delta) (1/256000)
  mean : |avg (scalarSource u d)| ≤ ε * G (waveQ d)
  source : ∀ f : R, avg f = 0 →
    |avg (f * scalarSource u d)| ≤ A * G (waveQ d) * W (grad chart f)
  coeff : ∀ x, Cap x ((g (u.core (low d))).q - scalarTest u d) ε
  deriv : ∀ x k, Cap x (dT chart k ((g (u.core (low d))).q - scalarTest u d)) ε
  test : H1 (waveTest u d) ≤ ε * G (waveQ d)
  rest : |avg (restK (u.core d) (u.core (low d)) (waveQ d) (u.P (low d)))| ≤
    ε * G (waveQ d)^2
  div : W (divT chart (waveP u d)) ≤ ε * G (waveQ d)

/-- The scalar corrector is needed only at the initial point of a secant.
All inequalities except the witness itself are independent of the tolerance. -/
structure Absorbed (u : Atlas s c) (d : TorusAtlas.State) (K : ℝ) : Prop where
  pos : 0 ≤ excess u d
  gradient : G (waveQ d) ≤ K * sqrt (excess u d)
  weak : ∀ F : Tensor R, |avg (pair F (waveP u d))| ≤ K * H1 F * sqrt (excess u d)
  choose : ∀ η : ℝ, 0 < η → ∃ f : R, avg f = 0 ∧
    L (pair (g (u.core (low d))).q (reduce (g (u.core (low d))).b (waveP u d) f) -
      avg (pair (g (u.core (low d))).q (waveP u d)) • (1:R)) ≤ η ∧
    M (reduce (g (u.core (low d))).b (waveP u d) f) + W (grad chart f) ≤
      K * (sqrt (excess u d) + η)

theorem absorb_weight (h : AbsorbData u d A ε) :
    1/2 ≤ eval 0 (g (u.core (low d))).w ∧ eval 0 (g (u.core (low d))).w ≤ 2 := by
  have hv := TorusStaticCurv.volume_bound (h.background 0) (by norm_num)
  rw [map_sub,map_one] at hv
  have hp := g_positive (u.core (low d)) 0
  rw [Osgood.Static.inv_density,← one_div]
  constructor
  · apply one_div_le_one_div_of_le hp
    linarith only [(abs_le.mp hv).2]
  · rw [div_le_iff₀ hp]
    linarith only [(abs_le.mp hv).1]

/-- The single real expression to be bounded below before reading
the excess in clock units. -/
def waveEnergy (u : Atlas s c) (d : TorusAtlas.State) : ℝ :=
  eval 0 (g (u.core (low d))).w * avg (kin (g (u.core (low d))).q (waveP u d) (waveP u d))
  - TorusStaticCurv.coeff (u.core d) (waveQ d)
  + avg (pair (waveTest u d) (waveP u d))
  + avg (restK (u.core d) (u.core (low d)) (waveQ d) (u.P (low d)))

theorem waveEnergy_eq (hd : Ball s u.t d) :
    excess u d = exp d.1 * theta u d * waveEnergy u d := by
  have hh := excess_test hd
  dsimp only at hh
  rw [kappa,low_w_value hd,smul_mul_assoc,one_mul,map_smul,smul_eq_mul] at hh
  exact hh

#print axioms absorb_weight
#print axioms waveEnergy_eq
end ADM.Quantum.Motion
