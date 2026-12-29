import ADMPositiveWave

/-!
# Symmetric realizations collapse on the full polynomial domain

Only the normal and two multipliers are needed to kill the constant
wave. Symmetry of all atom multiplications then propagates this zero to
the whole domain. Spatial constraints do not enter this argument.
-/
noncomputable section
namespace ADM.Quantum
open Wheeler TorusSpace FieldTest
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

def halfMultiplier := Positivity.mult region.calculus.value halfDensity

theorem mult_realWave (a : L) (F : Poly L) :
    Positivity.mult region.calculus.value a (region.realWave F) =
      region.realWave (.mul (.atom a) F) := by
  apply Subtype.ext
  funext z
  rw [Positivity.mult_apply, realWave_val, realWave_val, Poly.ev_mul, Poly.ev_atom,
    Complex.ofReal_mul]

private theorem realWave_congr {F G : Poly L}
    (e : ∀ z, Poly.ev (region.calculus.value z) F = Poly.ev (region.calculus.value z) G) :
    region.realWave F = region.realWave G := by
  apply Subtype.ext
  funext z
  rw [realWave_val, realWave_val, e z]

private theorem realWave_combination {F G P : Poly L} {c : ℝ}
    (e : ∀ z, Poly.ev (region.calculus.value z) F =
      c * Poly.ev (region.calculus.value z) G + Poly.ev (region.calculus.value z) P) :
    region.realWave F = (c : ℂ) • region.realWave G + region.realWave P := by
  rw [← realWave_scale, ← realWave_add]
  exact realWave_congr e

theorem ordered_VW (U : L) (β : ℝ) :
    ∃ p : Wave, orderedNormal U β (volumeMultiplier (region.realWave (.atom halfDensity))) =
      ((3 / 8 : ℝ) : ℂ) • region.realWave (.atom halfDensity) + volumeMultiplier p := by
  refine ⟨region.realWave (.add (.mul (.atom U) (.atom halfDensity))
    (.mul (.lit β) (.add (.mul (.lit (3 / 2)) (.atom halfDensity))
      (.atom (metricDilation.S halfDensity))))), ?_⟩
  rw [volumeMultiplier, mult_realWave, ordered_realWave, mult_realWave]
  apply realWave_combination
  intro z
  simp only [orderedPoly, Poly.ev_ordered, Poly.ev_H, Poly.ev_kin_mul, Poly.ev_kin_atom,
    Poly.ev_gamma_atom_atom, Poly.ev_add, Poly.ev_mul, Poly.ev_atom, Poly.ev_lit,
    Poly.ev_delta_mul, Poly.ev_delta_atom, metric_dilation_rate, volume_half_gamma]
  ring

theorem ordered_WW (U : L) (β : ℝ) :
    ∃ p : Wave, orderedNormal U β (halfMultiplier (region.realWave (.atom halfDensity))) =
      ((3 / 16 : ℝ) : ℂ) • region.realWave (.lit 1) + halfMultiplier p := by
  refine ⟨region.realWave (.add (.mul (.atom U) (.atom halfDensity))
    (.mul (.lit (2 * β)) (.atom (metricDilation.S halfDensity)))), ?_⟩
  rw [halfMultiplier, mult_realWave, ordered_realWave, mult_realWave]
  apply realWave_combination
  intro z
  simp only [orderedPoly, Poly.ev_ordered, Poly.ev_H, Poly.ev_kin_mul, Poly.ev_kin_atom,
    Poly.ev_gamma_atom_atom, Poly.ev_add, Poly.ev_mul, Poly.ev_atom, Poly.ev_lit,
    Poly.ev_delta_mul, Poly.ev_delta_atom, half_gamma]
  ring

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {j : Wave →ₗ[ℂ] K}

private theorem null_preimage {T A : Module.End ℂ Wave}
    (hT : formSymmetric j T) (hA : formSymmetric j A)
    {x y : Wave} {c : ℂ} (hc : c ≠ 0) (hx : j (A x) = 0) (hy : j y = 0)
    (e : ∃ p : Wave, T y = c • x + A p) : j x = 0 := by
  obtain ⟨p,hp⟩ := e
  have h := hT x y
  rw [hy, inner_zero_right, hp, map_add, map_smul, inner_add_right, inner_smul_right,
    ← hA x p, hx, inner_zero_left, add_zero] at h
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc)

/-- No realization in which these three operators are symmetric can
assign a nonzero norm to the constant wave. -/
theorem ordered_unit_null (U : L) (β : ℝ)
    (hH : formSymmetric j (orderedNormal U β))
    (hV : formSymmetric j volumeMultiplier) (hW : formSymmetric j halfMultiplier) :
    j (region.realWave (.lit 1)) = 0 := by
  have hv := ordered_volume_null U β hH hV
  have hswap : volumeMultiplier (region.realWave (.atom halfDensity)) =
      halfMultiplier volumeWave := by
    change volumeMultiplier (region.realWave (.atom halfDensity)) =
      halfMultiplier (region.realWave (.atom metric.v))
    rw [volumeMultiplier, halfMultiplier, mult_realWave, mult_realWave]
    exact realWave_congr (fun z => mul_comm _ _)
  have hvw : j (volumeMultiplier (region.realWave (.atom halfDensity))) = 0 := by
    rw [hswap]
    exact null_stable hW hv
  have hw := null_preimage hH hV (c := ((3 / 8 : ℝ) : ℂ)) (by norm_num) hvw hvw
    (ordered_VW U β)
  have e : halfMultiplier (region.realWave (.lit 1)) = region.realWave (.atom halfDensity) :=
    Positivity.mult_unit _ _
  exact null_preimage hH hW (c := ((3 / 16 : ℝ) : ℂ)) (by norm_num)
    (by rwa [e]) (null_stable hW hw) (ordered_WW U β)

theorem null_unit_span (hm : ∀ a, formSymmetric j (Positivity.mult region.calculus.value a))
    (h : j (region.realWave (.lit 1)) = 0) : j = 0 := by
  have ideal (F : Poly L) : ∀ G, j (region.realWave G) = 0 →
      j (region.realWave (.mul F G)) = 0 := by
    induction F with
    | lit c =>
      intro G hG
      rw [realWave_scale, map_smul, hG, smul_zero]
    | atom a =>
      intro G hG
      rw [← mult_realWave]
      exact null_stable (hm a) hG
    | add a b ha hb =>
      intro G hG
      have e : region.realWave (.mul (.add a b) G) =
          region.realWave (.add (.mul a G) (.mul b G)) :=
        realWave_congr (fun _ => add_mul _ _ _)
      rw [e, realWave_add, map_add, ha G hG, hb G hG, add_zero]
    | mul a b ha hb =>
      intro G hG
      have e : region.realWave (.mul (.mul a b) G) = region.realWave (.mul a (.mul b G)) :=
        realWave_congr (fun _ => mul_assoc _ _ _)
      rw [e]
      exact ha _ (hb G hG)
  apply wave_span
  intro F
  have e : region.realWave (.mul F (.lit 1)) = region.realWave F :=
    realWave_congr (fun _ => mul_one _)
  rw [← e]
  exact ideal F _ h

theorem ordered_form_zero (U : L) (β : ℝ)
    (hH : formSymmetric j (orderedNormal U β))
    (hm : ∀ a, formSymmetric j (Positivity.mult region.calculus.value a)) : j = 0 :=
  null_unit_span hm (ordered_unit_null U β hH (hm _) (hm _))

theorem normal_form_zero (u : Interaction) (Λ : ℝ)
    (hH : formSymmetric j (H u Λ 1))
    (hm : ∀ a, formSymmetric j (Positivity.mult region.calculus.value a)) : j = 0 := by
  refine ordered_form_zero (potentialDensity u Λ 1) 0 ?_ hm
  simpa only [orderedNormal, Positivity.corrected, Complex.ofReal_zero, zero_smul,
    add_zero, H, normal] using hH

#print axioms ordered_VW
#print axioms ordered_WW
#print axioms ordered_unit_null
#print axioms null_unit_span
#print axioms ordered_form_zero
#print axioms normal_form_zero
end ADM.Quantum
