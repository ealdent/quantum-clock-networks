import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Readings of place, time, direction and speed, and what it takes for a set of
   velocities to be a shift of the readings. -/
namespace Bundle
open Matrix MvPolynomial

/-! ## The readings and their functions -/

/-- A reading: five numbers for the place and time, and a basis of a
    two-level system for direction and speed. The second of the five is
    positive. -/
structure Reading where
  z : Fin 5 → ℝ
  G : Matrix (Fin 2) (Fin 2) ℂ
  det : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1
  pos : 0 < z 1

/-- The names of the coordinates. The last four are the conjugates of the
    middle four. -/
abbrev Name := Fin 5 ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)

def val (x : Reading) : Name → ℂ
  | .inl i => x.z i
  | .inr (.inl a) => x.G a.1 a.2
  | .inr (.inr a) => star (x.G a.1 a.2)

/-- A polynomial of the coordinates as a function of the reading. -/
noncomputable def ev : MvPolynomial Name ℂ →ₐ[ℂ] (Reading → ℂ) := aeval fun v x => val x v

/-- The functions of the reading. -/
def Fn : Type := ev.range
noncomputable instance : CommRing Fn := inferInstanceAs (CommRing ev.range)
noncomputable instance : Algebra ℂ Fn := inferInstanceAs (Algebra ℂ ev.range)

/-- The value of a function at a reading. -/
noncomputable def look (x : Reading) : Fn →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : Reading => ℂ) x).comp ev.range.val

theorem look_ext {a b : Fn} (h : ∀ x, look x a = look x b) : a = b := Subtype.ext (funext h)

/-- The function of a polynomial. -/
noncomputable def poly : MvPolynomial Name ℂ →ₐ[ℂ] Fn := ev.rangeRestrict
theorem poly_onto : Function.Surjective poly := ev.rangeRestrict_surjective
theorem look_poly (x : Reading) (p : MvPolynomial Name ℂ) : look x (poly p) = ev p x := rfl

theorem ev_X (v : Name) (x : Reading) : ev (X v) x = val x v := by simp [ev]

/-- A coordinate as a function. -/
noncomputable def co (v : Name) : Fn := poly (X v)
theorem look_co (x : Reading) (v : Name) : look x (co v) = val x v := ev_X v x

theorem Fn.ind {P : Fn → Prop} (num : ∀ c : ℂ, P (algebraMap ℂ Fn c)) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a v, P a → P (a * co v)) (b : Fn) : P b := by
  obtain ⟨p, rfl⟩ := poly_onto b
  induction p using MvPolynomial.induction_on with
  | C c => rw [show poly (C c) = algebraMap ℂ Fn c from poly.commutes c]; exact num c
  | add p q hp hq => rw [map_add]; exact add _ _ hp hq
  | mul_X p v hp => rw [map_mul]; exact mul _ v hp

theorem Fn.ext_der {D E : Derivation ℂ Fn Fn} (h : ∀ v, D (co v) = E (co v)) : D = E := by
  refine Derivation.ext fun b => Fn.ind (P := fun b => D b = E b) (fun c => ?_) (fun a b ha hb => ?_) (fun a v ha => ?_) b
  · show D _ = E _
    rw [Derivation.map_algebraMap, Derivation.map_algebraMap]
  · show D _ = E _
    rw [map_add, map_add, ha, hb]
  · show D _ = E _
    rw [Derivation.leibniz, Derivation.leibniz, ha, h]

/-- Velocities that keep the readings readings: real for the five numbers, and
    a change of basis without a trace for the rest. -/
def Tangent (f : Name → Fn) : Prop := ∀ x : Reading,
  (∀ i, ∃ t : ℝ, look x (f (.inl i)) = t) ∧
  (∃ a b c : ℂ, ∀ j, look x (f (.inr (.inl (0, j)))) = a * x.G 0 j + b * x.G 1 j ∧
    look x (f (.inr (.inl (1, j)))) = c * x.G 0 j - a * x.G 1 j) ∧
  ∀ a, look x (f (.inr (.inr a))) = star (look x (f (.inr (.inl a))))

/-- There is a curve of readings with these velocities. -/
theorem Tangent.curve {f : Name → Fn} (T : Tangent f) (x : Reading) :
    ∃ c : ℝ → Reading, c 0 = x ∧ ∀ v, HasDerivAt (fun t => val (c t) v) (look x (f v)) 0 := by
  obtain ⟨h1, ⟨a, b, d, h2⟩, h3⟩ := T x
  choose u hu using h1
  let e : ℝ → ℂ := fun t => Complex.exp (t * a)
  let e' : ℝ → ℂ := fun t => Complex.exp (-(t * a))
  have ee : ∀ t, e t * e' t = 1 := fun t => by simp only [e, e']; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let R1 : ℝ → Fin 2 → ℂ := fun t j => e' t * x.G 1 j + t * d * (e t * x.G 0 j)
  let R0 : ℝ → Fin 2 → ℂ := fun t j => e t * x.G 0 j + t * b * R1 t j
  let c : ℝ → Reading := fun t =>
    { z := fun i => if i = 1 then x.z 1 * Real.exp (t * (u 1 / x.z 1)) else x.z i + t * u i
      G := !![R0 t 0, R0 t 1; R1 t 0, R1 t 1]
      det := by
        simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, R0, R1]
        linear_combination ee t * (x.G 0 0 * x.G 1 1 - x.G 0 1 * x.G 1 0) + x.det
      pos := by simp only [if_true]; exact mul_pos x.pos (Real.exp_pos _) }
  have e0 : e 0 = 1 := by simp [e]
  have e0' : e' 0 = 1 := by simp [e']
  have id' : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have de : HasDerivAt e a 0 := by
    have := (id'.mul_const a).cexp
    simpa [e] using this
  have de' : HasDerivAt e' (-a) 0 := by
    have := (id'.mul_const a).neg.cexp
    simpa [e'] using this
  have dR1 : ∀ j, HasDerivAt (fun t => R1 t j) (d * x.G 0 j - a * x.G 1 j) 0 := fun j => by
    have := (de'.mul_const (x.G 1 j)).add ((id'.mul_const d).mul (de.mul_const (x.G 0 j)))
    refine this.congr_deriv ?_
    simp only [e0, Complex.ofReal_zero]; ring
  have r1 : ∀ j, R1 0 j = x.G 1 j := fun j => by simp [R1, e0']
  have dR0 : ∀ j, HasDerivAt (fun t => R0 t j) (a * x.G 0 j + b * x.G 1 j) 0 := fun j => by
    have := (de.mul_const (x.G 0 j)).add ((id'.mul_const b).mul (dR1 j))
    refine this.congr_deriv ?_
    simp only [r1, Complex.ofReal_zero]; ring
  have r0 : ∀ j, R0 0 j = x.G 0 j := fun j => by simp [R0, e0]
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨z, G, det, pos⟩ := x
    simp only [c, Reading.mk.injEq]
    refine ⟨funext fun i => ?_, ?_⟩
    · split_ifs with h
      · rw [h]; simp
      · simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [r0, r1]
  · have dG : ∀ i j, HasDerivAt (fun t => (c t).G i j) (look x (f (.inr (.inl (i, j))))) 0 := fun i j => by
      fin_cases i
      · refine HasDerivAt.congr_deriv (f' := a * x.G 0 j + b * x.G 1 j) ?_ (h2 j).1.symm
        fin_cases j <;> exact dR0 _
      · refine HasDerivAt.congr_deriv (f' := d * x.G 0 j - a * x.G 1 j) ?_ (h2 j).2.symm
        fin_cases j <;> exact dR1 _
    rintro (i | ⟨i, j⟩ | ⟨i, j⟩)
    · show HasDerivAt (fun t => ((c t).z i : ℂ)) _ 0
      rw [hu]
      refine HasDerivAt.ofReal_comp ?_
      by_cases h : i = 1
      · subst h
        have h : HasDerivAt (fun t : ℝ => x.z 1 * Real.exp (t * (u 1 / x.z 1))) (u 1) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).mul_const (u 1 / x.z 1)).exp).const_mul (x.z 1)
          refine this.congr_deriv ?_
          have := x.pos.ne'
          simp; field_simp
        simpa [c] using h
      · have : HasDerivAt (fun t : ℝ => x.z i + t * u i) (u i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (x.z i)
        simpa [c, h] using this
    · exact dG i j
    · show HasDerivAt (fun t => star ((c t).G i j)) _ 0
      rw [h3]
      exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (dG i j)

/-- The rate of change of a function along a curve of readings. -/
theorem chain {f : Name → Fn} {F : Name → MvPolynomial Name ℂ} (hF : ∀ v, poly (F v) = f v) {x : Reading}
    {c : ℝ → Reading} (c0 : c 0 = x) (hc : ∀ v, HasDerivAt (fun t => val (c t) v) (look x (f v)) 0)
    (p : MvPolynomial Name ℂ) : HasDerivAt (fun t => ev p (c t)) (ev (mkDerivation ℂ F p) x) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : (fun t => ev (C a) (c t)) = fun _ => a := by funext t; simp [ev]
    rw [this, derivation_C, map_zero]; exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]; exact hp.add hq
  | mul_X p v hp =>
    have h1 : ∀ t, ev (p * X v) (c t) = ev p (c t) * val (c t) v := fun t => by
      rw [map_mul, Pi.mul_apply, ev_X]
    have h2 : ev (mkDerivation ℂ F (p * X v)) x = ev (mkDerivation ℂ F p) x * val x v + ev p x * look x (f v) := by
      rw [Derivation.leibniz, mkDerivation_X, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Pi.add_apply,
        Pi.mul_apply, Pi.mul_apply, ev_X, ← hF, look_poly]
      ring
    simp only [h1]
    rw [h2]
    have := hp.mul (hc v)
    rwa [c0] at this

theorem keep {f : Name → Fn} (T : Tangent f) {F : Name → MvPolynomial Name ℂ} (hF : ∀ v, poly (F v) = f v)
    {p : MvPolynomial Name ℂ} (hp : ev p = 0) : ev (mkDerivation ℂ F p) = 0 := by
  funext x
  obtain ⟨c, c0, hc⟩ := T.curve x
  have h := chain hF c0 hc p
  have : (fun t => ev p (c t)) = fun _ => 0 := funext fun t => congrFun hp (c t)
  rw [this] at h
  exact h.unique (hasDerivAt_const _ _)

/-- A shift of the polynomials that respects a quotient is a shift of the
    quotient. -/
theorem descend {A M : Type*} [CommRing A] [CommRing M] [Algebra ℂ A] [Algebra ℂ M] (π : A →ₐ[ℂ] M)
    (hπ : Function.Surjective π) (d : Derivation ℂ A A) (h : ∀ a, π a = 0 → π (d a) = 0) :
    ∃ D : Derivation ℂ M M, ∀ a, D (π a) = π (d a) :=
  ⟨Derivation.liftOfSurjective hπ h, fun a => Derivation.liftOfSurjective_apply hπ h a⟩

/-- Such velocities are a shift of the readings. -/
theorem Tangent.make {f : Name → Fn} (T : Tangent f) : ∃ D : Derivation ℂ Fn Fn, ∀ v, D (co v) = f v := by
  choose F hF using fun v => poly_onto (f v)
  have h : ∀ p, poly p = 0 → poly (mkDerivation ℂ F p) = 0 := fun p hp =>
    Subtype.ext (keep T hF (congrArg Subtype.val hp))
  obtain ⟨D, hD⟩ := descend poly poly_onto (mkDerivation ℂ F) h
  exact ⟨D, fun v => by rw [co, hD, mkDerivation_X, hF]⟩

/-! ## Complex conjugation -/

theorem has_bar (b : Fn) : ∃ c : Fn, ∀ x, look x c = star (look x b) := by
  induction b using Fn.ind with
  | num c => exact ⟨algebraMap ℂ Fn (star c), fun x => by rw [AlgHom.commutes, AlgHom.commutes]; rfl⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, fun x => by rw [map_add, map_add, star_add, hc, hd]⟩
  | mul a v ha =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ : ∃ d : Fn, ∀ x, look x d = star (look x (co v)) := by
      rcases v with i | a | a
      · exact ⟨co (.inl i), fun x => by rw [look_co]; exact (Complex.conj_ofReal _).symm⟩
      · exact ⟨co (.inr (.inr a)), fun x => by rw [look_co, look_co]; rfl⟩
      · exact ⟨co (.inr (.inl a)), fun x => by rw [look_co, look_co]; exact (star_star _).symm⟩
    exact ⟨c * d, fun x => by rw [map_mul, map_mul, star_mul', hc, hd]⟩

/-- The complex conjugate of a function. -/
noncomputable def bar : Fn →+* Fn where
  toFun b := (has_bar b).choose
  map_one' := look_ext fun x => by rw [(has_bar 1).choose_spec, map_one, star_one]
  map_zero' := look_ext fun x => by rw [(has_bar 0).choose_spec, map_zero, star_zero]
  map_add' a b := look_ext fun x => by
    rw [(has_bar _).choose_spec, map_add, map_add, (has_bar _).choose_spec, (has_bar _).choose_spec, star_add]
  map_mul' a b := look_ext fun x => by
    rw [(has_bar _).choose_spec, map_mul, map_mul, (has_bar _).choose_spec, (has_bar _).choose_spec, star_mul']

theorem look_bar (x : Reading) (b : Fn) : look x (bar b) = star (look x b) := (has_bar b).choose_spec x

/-- The shifts of the readings are real. -/
theorem Tangent.bar {f : Name → Fn} (T : Tangent f) {D : Derivation ℂ Fn Fn} (hD : ∀ v, D (co v) = f v) (b : Fn) :
    D (bar b) = bar (D b) := by
  induction b using Fn.ind with
  | num c =>
    have e : Bundle.bar (algebraMap ℂ Fn c) = algebraMap ℂ Fn (star c) := look_ext fun x => by
      rw [look_bar, AlgHom.commutes, AlgHom.commutes]; rfl
    rw [e, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul a v ha =>
    have h : D (Bundle.bar (co v)) = Bundle.bar (D (co v)) := by
      rcases v with i | a | a
      · have e : Bundle.bar (co (.inl i)) = co (.inl i) := look_ext fun x => by
          rw [look_bar, look_co]; exact Complex.conj_ofReal _
        rw [e, hD]
        refine look_ext fun x => ?_
        obtain ⟨t, ht⟩ := (T x).1 i
        rw [look_bar, ht]; exact (Complex.conj_ofReal _).symm
      · have e : Bundle.bar (co (.inr (.inl a))) = co (.inr (.inr a)) := look_ext fun x => by
          rw [look_bar, look_co, look_co]; rfl
        rw [e, hD, hD]
        exact look_ext fun x => by rw [look_bar]; exact (T x).2.2 a
      · have e : Bundle.bar (co (.inr (.inr a))) = co (.inr (.inl a)) := look_ext fun x => by
          rw [look_bar, look_co, look_co]; exact star_star _
        rw [e, hD, hD]
        exact look_ext fun x => by rw [look_bar, (T x).2.2 a, star_star]
    rw [map_mul, Derivation.leibniz, ha, h, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul]

#print axioms Tangent.curve
#print axioms Tangent.make
#print axioms Tangent.bar
end Bundle
