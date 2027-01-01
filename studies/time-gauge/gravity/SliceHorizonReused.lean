import SliceHorizonClassical

/-! # The same decision bound holds with the previous port output as input -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
variable {V : R} {n : ℕ}

theorem final_space (hc : 0 < hubble c) (t : ℝ) (s : Menu c) :
    Spacelike (s.val.target c (conformal c (flat t))).1 := by
  rw [flat_conformal]
  exact (s.property.works hc (eta_neg hc _)).space

def readPort (hc : 0 < hubble c) (k : Spacelike V) (t : ℝ) (s : Menu c) :=
  port (final_space hc t s) k (s.val.target c (conformal c (flat t))).2 s.val.port (1/16)

theorem readPort_norm (hc : 0 < hubble c) (k : Spacelike V) (t : ℝ) (s : Menu c)
    (x : Space) (u : Bool) :
    ‖readPort hc k t s u x‖^2 = coin (law c t s) u * ‖x‖^2 := by
  rw [readPort,port_sq]
  cases u <;> simp only [coin,law,Setting.prob,Bool.false_eq_true,↓reduceIte] <;> ring

def tally (hc : 0 < hubble c) (k : Spacelike V) (t : ℝ) :
    {j : ℕ} → Policy (Menu c) j → Space → ℝ
  | _, .vote a, x => a.val * ‖x‖^2
  | _, .random a l r, x => mix a (tally hc k t l x) (tally hc k t r x)
  | _, .ask s l r, x =>
    tally hc k t l (readPort hc k t s true x) + tally hc k t r (readPort hc k t s false x)

theorem tally_eq (hc : 0 < hubble c) (k : Spacelike V) (t : ℝ)
    (P : Policy (Menu c) n) (x : Space) :
    tally hc k t P x = result (law c t) P * ‖x‖^2 := by
  induction P generalizing x with
  | vote a => rfl
  | random a l r hl hr => rw [tally,result,hl,hr]; unfold mix; ring
  | ask i l r hl hr =>
    rw [tally,result,hl,hr,readPort_norm,readPort_norm]
    simp only [mix,coin,Bool.false_eq_true,↓reduceIte]
    ring

theorem reused_lower (hc : 0 < hubble c) (hu : 0 < u) (k : Spacelike V)
    (P : Policy (Menu c) n) {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : 0 < e) (hf : e ≤ 1/4) (ha : 1-e ≤ tally hc k t P x)
    (hb : tally hc k (t+u) P y ≤ e) :
    size c t ^ 2 * Real.log (1/e) ≤ 16 * n * lag c u ^ 2 := by
  rw [tally_eq,hx,one_pow,mul_one] at ha
  rw [tally_eq,hy,one_pow,mul_one] at hb
  exact adaptive_lower hc hu P he hf ha hb
#print axioms final_space
#print axioms readPort_norm
#print axioms tally_eq
#print axioms reused_lower

end ADM.Slice.GraphFlux.ProperNormal.Horizon
