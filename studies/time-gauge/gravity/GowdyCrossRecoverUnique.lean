import GowdyCrossRecoverWaves

/-! # Uniqueness from characteristic uniqueness

The sum of the first characteristic pair determines the first field's
time derivative. Recovering its values then fixes the multiplier on the
second pair. The argument compares fields only at positive time. -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

variable {φ' ψ' : Field}

private theorem equal_from_time {f g : Field} (hf : Smooth2 f) (hg : Smooth2 g)
    (hs : 0 < s) (hi : ∀ x, f (s,x) = g (s,x))
    (hd : ∀ p : ℝ × ℝ, 0 < p.1 → dt f p = dt g p) (p : ℝ × ℝ) (hp : 0 < p.1) :
    f p = g p := by
  have h : (∫ t in s..p.1, dt f (t,p.2)) = ∫ t in s..p.1, dt g (t,p.2) :=
    intervalIntegral.integral_congr fun t ht => hd (t,p.2) (time_pos hs hp ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (t,p.2))
      (fun t ht => hf.regular.t (t,p.2) (time_pos hs hp ht)) (time_integrable hf.first_t.cont hs hp p.2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (t,p.2))
      (fun t ht => hg.regular.t (t,p.2) (time_pos hs hp ht)) (time_integrable hg.first_t.cont hs hp p.2),
    hi p.2] at h
  exact sub_left_inj.mp h

theorem Waves.unique_fields (h : Waves φ ψ) (k : Waves φ' ψ') (hs : 0 < s)
    (ht : Trace s d e φ ψ) (ht' : Trace s d e φ' ψ')
    (he : ∀ i (p : ℝ × ℝ), 0 < p.1 → fields φ ψ i p = fields φ' ψ' i p) :
    ∀ p : ℝ × ℝ, 0 < p.1 → φ p = φ' p ∧ ψ p = ψ' p := by
  have hφ : ∀ p : ℝ × ℝ, 0 < p.1 → φ p = φ' p := by
    refine equal_from_time h.phi k.phi hs (fun x => (ht x).1.trans (ht' x).1.symm) ?_
    intro p hp
    have ha := he (true,true) p hp
    have hb := he (false,true) p hp
    simp [fields,speed] at ha hb
    linarith
  have hψ : ∀ p : ℝ × ℝ, 0 < p.1 → ψ p = ψ' p := by
    refine equal_from_time h.psi k.psi hs
      (fun x => (ht x).2.2.1.trans (ht' x).2.2.1.symm) ?_
    intro p hp
    have hc (b : Bool) : dt ψ p - speed b * dx ψ p = dt ψ' p - speed b * dx ψ' p := by
      apply mul_left_cancel₀ (exp_pos (φ' p - log p.1)).ne'
      simpa only [fields,Bool.false_eq_true,if_false,hφ p hp] using he (b,false) p hp
    have ha := hc true
    have hb := hc false
    simp [speed] at ha hb
    linarith
  exact fun p hp => ⟨hφ p hp,hψ p hp⟩

theorem Waves.unique (h : Waves φ ψ) (k : Waves φ' ψ') (hun : Uniqueness) (hs : 0 < s)
    (ht : Trace s d e φ ψ) (ht' : Trace s d e φ' ψ') :
    ∀ p : ℝ × ℝ, 0 < p.1 → φ p = φ' p ∧ ψ p = ψ' p := by
  refine h.unique_fields k hs ht ht' ?_
  intro i p hp
  have hl := lt_min hs hp
  have hlr := (min_le_left s p.1).trans (le_max_left s p.1)
  exact hun (h.solves _ _ hl hlr) (k.solves _ _ hl hlr) hl (s := s)
    ⟨min_le_left _ _,le_max_left _ _⟩
    (fun j x => (h.initial_eq hs ht j x).trans (k.initial_eq hs ht' j x).symm) i p.1 p.2
    ⟨min_le_right _ _,le_max_right _ _⟩

#print axioms Waves.unique_fields
#print axioms Waves.unique

end ADM.Gowdy.Cross.Char
