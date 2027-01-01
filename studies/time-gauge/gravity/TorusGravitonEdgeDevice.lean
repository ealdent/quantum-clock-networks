import TorusGravitonEdgeInvert
import TorusGravitonEdgeFlow

/-! # A 24-site torus device for projective phases at four frequencies

Each tone uses three forward lattice vectors. The two polarizations of
each vector carry the same initial line and record its two quadratures.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open LatticeCharge (Site)

abbrev Channel := Fin 4 × Fin 3 × Fin 2

def tone : Fin 4 → ℝ := ![1, 2, Real.sqrt 2, 2 * Real.sqrt 2]

theorem tone_pos (f : Fin 4) : 0 < tone f := by
  fin_cases f <;> simp [tone]

theorem tone_le (f : Fin 4) : tone f ≤ 4 := by
  have h : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  fin_cases f <;> simp [tone] <;> linarith

/-- Use axis a for the first two tones and the sum of the other two axes
for the last two tones. The second tone of each pair doubles the vector. -/
private def deviceWave (f : Fin 4) (a : Fin 3) : LatticeTT.Lattice := fun i =>
  let d : ℤ := ![1, 2, 1, 2] f
  if f < 2 then (if i = a then d else 0) else (if i = a then 0 else d)

private theorem device_forward : ∀ f a, TensorForm.Forward (deviceWave f a) := by
  unfold TensorForm.Forward
  decide

def sensor (j : Channel) : Site :=
  (⟨deviceWave j.1 j.2.1, device_forward _ _⟩, j.2.2)

theorem sensor_injective : Function.Injective sensor := by
  have h : ∀ f g a b, deviceWave f a = deviceWave g b → f = g ∧ a = b := by decide
  rintro ⟨f, a, c⟩ ⟨g, b, d⟩ he
  obtain ⟨hf, ha⟩ := h f g a b (congrArg (fun i : Site => i.1.val) he)
  exact Prod.ext hf (Prod.ext ha (congrArg (fun i : Site => i.2) he))

theorem sensor_freq (j : Channel) : siteFreq (sensor j) = tone j.1 := by
  rcases j with ⟨f, a, c⟩
  change Real.sqrt (LatticeTT.freqSq (deviceWave f a)) = tone f
  rw [Real.sqrt_eq_iff_eq_sq (LatticeTT.freqSq_nonneg _) (tone_pos f).le,
    LatticeTT.freqSq, Fin.sum_univ_three]
  fin_cases f <;> fin_cases a <;>
    norm_num [deviceWave, tone, Fin.lt_def, Fin.ext_iff, mul_pow, Real.sq_sqrt]

def sites : Finset Site := Finset.univ.image sensor

theorem sensor_mem (j : Channel) : sensor j ∈ sites :=
  Finset.mem_image_of_mem sensor (Finset.mem_univ j)

theorem sites_card : sites.card = 24 := by
  rw [sites, Finset.card_image_of_injective _ sensor_injective]
  simp [Channel]

def seedQ : Fin 3 → ℝ := ![1, 0, 1]
def seedP : Fin 3 → ℝ := ![0, 1, 1]

theorem seed_ne (j : Fin 3) : seedQ j ≠ 0 ∨ seedP j ≠ 0 := by
  fin_cases j <;> simp [seedQ, seedP]

def tap : Fin 2 → ℂ := ![1, -Complex.I]

theorem tap_unit (j : Fin 2) : ‖tap j‖ = 1 := by
  fin_cases j <;> simp [tap]

def initial (i : Site) : ℂ :=
  let j := Function.invFun sensor i
  ray (seedQ j.2.1) (seedP j.2.1)

theorem initial_sensor (j : Channel) :
    initial (sensor j) = ray (seedQ j.2.1) (seedP j.2.1) := by
  simp only [initial, Function.leftInverse_invFun sensor_injective j]

theorem initial_unit (i : Site) : ‖initial i‖ = 1 :=
  ray_norm (seed_ne _)

abbrev Parameters := ℝ × ℝ × ℝ

def signature (p : Parameters) (j : Channel) : ℝ :=
  (tap j.2.2 * phase (tone j.1 * p.1) p.2.1 p.2.2 (seedQ j.2.1) (seedP j.2.1)).re

theorem signature_cont : ContinuousOn signature {p | p.1 ≠ 0} := by
  refine continuousOn_pi.mpr fun j p hp => ?_
  let scale : Parameters → Parameters := fun v => (tone j.1 * v.1, v.2)
  have hs : Continuous scale := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hc := phase_continuous (z := scale p) (mul_ne_zero (tone_pos j.1).ne' hp)
    (seed_ne j.2.1)
  exact (Complex.continuous_re.continuousAt.comp
    ((continuousAt_const (y := tap j.2.2)).mul (hc.comp hs.continuousAt))).continuousWithinAt

private theorem taps_eq_iff (z w : ℂ) :
    (∀ c, (tap c * z).re = (tap c * w).re) ↔ z = w := by
  constructor
  · intro h
    exact Complex.ext (by simpa [tap] using h 0) (by simpa [tap] using h 1)
  · rintro rfl c
    rfl

theorem signature_eq_iff (p r : Parameters) :
    signature p = signature r ↔
      SamePhase p.1 p.2.1 p.2.2 r.1 r.2.1 r.2.2 ∧
      SamePhase (2 * p.1) p.2.1 p.2.2 (2 * r.1) r.2.1 r.2.2 ∧
      SamePhase (Real.sqrt 2 * p.1) p.2.1 p.2.2 (Real.sqrt 2 * r.1) r.2.1 r.2.2 ∧
      SamePhase (2 * (Real.sqrt 2 * p.1)) p.2.1 p.2.2
        (2 * (Real.sqrt 2 * r.1)) r.2.1 r.2.2 := by
  simp only [funext_iff, Channel, Prod.forall, signature, taps_eq_iff]
  simp [Fin.forall_fin_succ, tone, seedQ, seedP, SamePhase, mul_assoc]

#print axioms tone_pos
#print axioms tone_le
#print axioms sensor_injective
#print axioms sensor_freq
#print axioms sensor_mem
#print axioms sites_card
#print axioms seed_ne
#print axioms tap_unit
#print axioms initial_sensor
#print axioms initial_unit
#print axioms signature_cont
#print axioms signature_eq_iff

end ADM.Quantum.Osgood.Pair.Edge
