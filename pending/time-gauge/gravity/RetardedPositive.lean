import RetardedExtract
import ADMVolumeSpatial

/-! # A finite strictly signed kinetic witness at one nonzero lapse

The lapse may change sign or have zero mean. The auxiliary profile is
a coordinate sine or cosine chosen from the lapse alone.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def detector (s a : R) : L := density s a a (s*s) (s*1)

theorem detector_at (z : Q) (x : Point) (s a : R) :
    eval x (region.read z (detector s a)) =
      2 * eval x s ^ 4 * (eval x (region.read z Half.factor))^3 *
      (1 + eval x (phi z)^2 / 8) * eval x (chart.dir ((g z).metricShift 1 a) a) := by
  rw [detector,density_at,map_mul,mul_one]
  ring

theorem detector_pos (s a : R) {x : Point} (hs : eval x s ≠ 0) (ha : gradientAt a x ≠ 0)
    (z : Q) : 0 < region.calculus.value z (detector s a) := by
  change 0 < avg (region.read z (detector s a))
  apply avg_pos_of_point _ _ x
  · rw [detector_at,deform_energy]
    have h1 := Half.factor_pos z x
    have h2 := (inverse_positive z x).2 _ ha
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (show 0 < eval x s ^ 4 by positivity))
      (pow_pos h1 _)) (by positivity)) h2
  · intro y
    rw [detector_at,deform_energy]
    have h1 := Half.factor_pos z y
    exact mul_nonneg (by positivity) ((inverse_positive z y).posSemidef.2 _)

theorem trig_detector {s : R} (hs : s ≠ 0) :
    ∃ a, (a = sn 0 ∨ a = cs 0) ∧ ∀ z, 0 < region.calculus.value z (detector s a) := by
  obtain ⟨x,hx⟩ : ∃ x, eval x s ≠ 0 := by
    by_contra! e
    exact hs (eval_ext fun y => by rw [e,map_zero])
  by_cases hc : eval x (cs 0) = 0
  · refine ⟨cs 0, Or.inr rfl, detector_pos s _ hx ?_⟩
    intro h
    have e := congrFun h 0
    simp only [gradientAt,d_cs,if_true,map_neg,Pi.zero_apply,neg_eq_zero] at e
    have k := congrArg (eval x) (circle 0)
    rw [map_add,map_pow,map_pow,map_one,e,hc] at k
    norm_num at k
  · refine ⟨sn 0, Or.inl rfl, detector_pos s _ hx ?_⟩
    intro h
    have e := congrFun h 0
    simp only [gradientAt,d_sn,if_true,Pi.zero_apply] at e
    exact hc e

def insertPair (u : Interaction) (Λ : ℝ) (s f k : R) : Wave :=
  mult (probe k) (response u Λ s f (Half.halfH u Λ s seed))

def trial (u : Interaction) (Λ : ℝ) (s a : R) : Wave :=
  insertPair u Λ s (a*s) (a*1) + insertPair u Λ s (a*s) (a*1) -
    insertPair u Λ s (a*a*s) 1 - insertPair u Λ s s (a*a*1)

theorem kinetic_pair (u : Interaction) (Λ : ℝ) (s f k : R) :
    Half.halfK s (insertPair u Λ s f k) = -word u Λ s s s f k := by
  rw [insertPair,Half.halfH_seed,response_atom,kinetic,word_eq]

theorem kinetic_trial (u : Interaction) (Λ : ℝ) (s a : R) :
    Half.halfK s (trial u Λ s a) = -atom (detector s a) := by
  rw [detector,← polarization u Λ (r := s) (t := s),difference,trial]
  simp only [map_sub,map_add,kinetic_pair]
  abel

theorem negative_trial (u : Interaction) (Λ : ℝ) {s : R} (hs : s ≠ 0) :
    ∃ a, ∀ z, ((Half.halfK s (trial u Λ s a)).val z).re < 0 := by
  obtain ⟨a,_,ha⟩ := trig_detector hs
  refine ⟨a,fun z => ?_⟩
  rw [kinetic_trial,Submodule.coe_neg,Pi.neg_apply,atom_apply,Complex.neg_re,
    Complex.ofReal_re,neg_lt_zero]
  exact ha z

#print axioms detector_at
#print axioms detector_pos
#print axioms trig_detector
#print axioms kinetic_trial
#print axioms negative_trial
end ADM.Quantum.Retarded
