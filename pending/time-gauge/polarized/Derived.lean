import Obeys
import Whirl

/- **The metric with both polarizations obeys Einstein's equations.** The splitting of `Whirl` depends smoothly on the event. So the general theorem of `Obeys` applies: there is a potential for the metric. -/
namespace Derived
open Least Parted Obeys
open Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix

section general
variable {ι : Type*} [Fintype ι]

/-- A matrix that depends on a real number has a derivative. -/
def Derives (F : ℝ → Matrix ι ι ℂ) (F' : Matrix ι ι ℂ) (t : ℝ) : Prop := ∀ a b, HasDerivAt (fun t => F t a b) (F' a b) t

omit [Fintype ι] in
theorem Derives.unique {F : ℝ → Matrix ι ι ℂ} {A B : Matrix ι ι ℂ} {t : ℝ} (h : Derives F A t) (k : Derives F B t) : A = B := by
  ext a b
  exact (h a b).unique (k a b)

theorem Derives.sandwich {Y g : ℝ → Matrix ι ι ℂ} {Y' g' : Matrix ι ι ℂ} {t : ℝ} (hY : Derives Y Y' t) (hg : Derives g g' t) : Derives (fun t => (Y t)ᴴ * g t * Y t) (Y'ᴴ * g t * Y t + (Y t)ᴴ * g' * Y t + (Y t)ᴴ * g t * Y') t := fun a b => by
  have c : ∀ x y, HasDerivAt (fun t => conj (Y t x y)) (conj (Y' x y)) t := fun x y => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hY x y)
  have := HasDerivAt.fun_sum (u := Finset.univ) fun d _ => (HasDerivAt.fun_sum (u := Finset.univ) fun e _ => (c e a).fun_mul (hg e d)).fun_mul (hY d b)
  refine this.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, ← Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]

variable [DecidableEq ι]

/-- **A splitting that depends smoothly on the event moves in the way needed for the potential.** -/
theorem moves {M M' : ℝ → Matrix ι ι ℂ} (hM : ∀ t, Derives M (M' t) t) {g : ℝ → ℝ → Matrix ι ι ℂ} {Y X : ℝ → ℝ → ℂ → Matrix ι ι ℂ}
    (cut : ∀ ρ τ, 0 < ρ → Cut (fun θ => M (τ + ρ * Real.cos θ)) (g ρ τ) (Y ρ τ) (X ρ τ)) {ρ τ : ℝ} (ρ0 : 0 < ρ) {gτ gρ : Matrix ι ι ℂ} {Yτ Yρ Yz : ℂ → Matrix ι ι ℂ}
    (dgτ : Derives (fun t => g ρ t) gτ τ) (dgρ : Derives (fun r => g r τ) gρ ρ) (dYτ : ∀ z, ‖z‖ ≤ 1 → Derives (fun t => Y ρ t z) (Yτ z) τ) (dYρ : ∀ z, ‖z‖ ≤ 1 → Derives (fun r => Y r τ z) (Yρ z) ρ)
    (dYz : ∀ z, ‖z‖ ≤ 1 → ∀ a b, HasDerivAt (fun z => Y ρ τ z a b) (Yz z a b) z) (goodτ : ∀ a b, Good fun z => Yτ z a b) (goodρ : ∀ a b, Good fun z => Yρ z a b) (goodz : ∀ a b, Good fun z => Yz z a b) :
    Moves ρ (fun θ => M' (τ + ρ * Real.cos θ)) (g ρ τ) gτ gρ (Y ρ τ) (X ρ τ) Yτ Yρ Yz := by
  have hz : ∀ θ, ‖rim θ‖ ≤ 1 := fun θ => by simpa using rim_mem θ
  have near : ∀ᶠ r in 𝓝 ρ, 0 < r := lt_mem_nhds ρ0
  refine ⟨fun θ => ?_, fun θ => ?_, fun θ => ?_, (cut ρ τ ρ0).back, goodτ, goodρ, goodz, (cut ρ τ ρ0).start', ?_, ?_, (cut ρ τ ρ0).inverse⟩
  · have a : Derives (fun t => M (t + ρ * Real.cos θ)) (M' (τ + ρ * Real.cos θ)) τ := fun a b => by
      exact (hM (τ + ρ * Real.cos θ) a b).comp_add_const τ (ρ * Real.cos θ)
    have b := (dYτ _ (hz θ)).sandwich dgτ
    refine a.unique fun x y => (b x y).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact congrFun (congrFun ((cut ρ t ρ0).splits θ) x) y
  · have a : Derives (fun r => M (τ + r * Real.cos θ)) ((Real.cos θ : ℂ) • M' (τ + ρ * Real.cos θ)) ρ := fun a b => by
      have := (hM (τ + ρ * Real.cos θ) a b).scomp ρ (((hasDerivAt_id ρ).mul_const (Real.cos θ)).const_add τ)
      simpa using this
    have b := (dYρ _ (hz θ)).sandwich dgρ
    refine a.unique fun x y => (b x y).congr_of_eventuallyEq ?_
    filter_upwards [near] with r hr
    exact congrFun (congrFun ((cut r τ hr).splits θ) x) y
  · have a : Derives (fun s => M (τ + ρ * Real.cos s)) ((-(ρ * Real.sin θ) : ℂ) • M' (τ + ρ * Real.cos θ)) θ := fun a b => by
      have := (hM (τ + ρ * Real.cos θ) a b).scomp θ (((Real.hasDerivAt_cos θ).const_mul ρ).const_add τ)
      simpa using this
    have c : Derives (fun s => Y ρ τ (rim s)) ((Complex.I * rim θ) • Yz (rim θ)) θ := fun a b => by
      have r : HasDerivAt rim (rim θ * Complex.I) θ := by simpa [rim, circleMap] using hasDerivAt_circleMap 0 1 θ
      have := (dYz _ (hz θ) a b).comp θ r
      refine this.congr_deriv ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    have d : Derives (fun _ => g ρ τ) 0 θ := fun a b => hasDerivAt_const θ _
    have b := c.sandwich d
    have e := a.unique fun x y => (b x y).congr_of_eventuallyEq (Eventually.of_forall fun s => congrFun (congrFun ((cut ρ τ ρ0).splits s) x) y)
    rw [e, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · refine (dYτ 0 (by simp)).unique fun a b => (hasDerivAt_const τ ((1 : Matrix ι ι ℂ) a b)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact congrFun (congrFun (cut ρ t ρ0).start a) b
  · refine (dYρ 0 (by simp)).unique fun a b => (hasDerivAt_const ρ ((1 : Matrix ι ι ℂ) a b)).congr_of_eventuallyEq ?_
    filter_upwards [near] with r hr
    exact congrFun (congrFun (cut r τ hr).start a) b
end general

/-! ### The factors move smoothly -/

section smooth
open Whirl

/-- The change of the logarithm of `half`. -/
noncomputable def sway (u u' z : ℂ) : ℂ := u' / (2 * (1 - u * z))

variable {u v : ℝ → ℂ} {u' v' z : ℂ} {t : ℝ}

theorem sway_ne {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - u * z ≠ 0 := fun h => by
  have := half_re hu hz
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

theorem sway_good {u : ℂ} (hu : ‖u‖ < 1) (u' : ℂ) : Good (sway u u') := by
  have : sway u u' = fun z => u' / 2 * (1 - u * z)⁻¹ := by
    funext z
    rw [sway, div_mul_eq_div_div, div_eq_mul_inv]
  rw [this]
  exact (Good.const _).mul (Pulses.good_inv hu)

theorem half_moves (h : HasDerivAt u u' t) (hu : ‖u t‖ < 1) (hz : ‖z‖ ≤ 1) : HasDerivAt (fun t => half (u t) z) (half (u t) z * (z * sway (u t) u' z)) t := by
  have d : HasDerivAt (fun t => 1 - u t * z) (-(u' * z)) t := by simpa using (h.mul_const z).const_sub 1
  have e : HasDerivAt (fun t => Complex.log (1 - u t * z)) ((1 - u t * z)⁻¹ * -(u' * z)) t := HasDerivAt.comp (h₂ := Complex.log) t (log_derives (Or.inl (half_re hu hz))) d
  refine ((e.div_const 2).fun_neg.cexp).congr_deriv ?_
  have := sway_ne hu hz
  rw [half, sway]
  field_simp

theorem half_along {u : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) : HasDerivAt (half u) (half u z * sway u u z) z := by
  have d : HasDerivAt (fun z => 1 - u * z) (-u) z := by simpa using ((hasDerivAt_id z).const_mul u).const_sub 1
  have e : HasDerivAt (fun z => Complex.log (1 - u * z)) ((1 - u * z)⁻¹ * -u) z := HasDerivAt.comp (h₂ := Complex.log) z (log_derives (Or.inl (half_re hu hz))) d
  refine ((e.div_const 2).fun_neg.cexp).congr_deriv ?_
  have := sway_ne hu hz
  rw [half, sway]
  field_simp

/-- The change of the logarithm of `fourth`. -/
noncomputable def stir (a b a' b' z : ℂ) : ℂ := sway a a' z + sway (conj a) (conj a') z + (sway b b' z + sway (conj b) (conj b') z)

theorem conj_moves (h : HasDerivAt u u' t) : HasDerivAt (fun t => conj (u t)) (conj u') t := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem conj_small {u : ℂ} (h : ‖u‖ < 1) : ‖conj u‖ < 1 := by rwa [RCLike.norm_conj]

theorem fourth_moves (h : HasDerivAt u u' t) (k : HasDerivAt v v' t) (hu : ‖u t‖ < 1) (hv : ‖v t‖ < 1) (hz : ‖z‖ ≤ 1) : HasDerivAt (fun t => fourth (u t) (v t) z) (fourth (u t) (v t) z * (z * stir (u t) (v t) u' v' z)) t := by
  refine (((half_moves h hu hz).fun_mul (half_moves (conj_moves h) (conj_small hu) hz)).fun_mul ((half_moves k hv hz).fun_mul (half_moves (conj_moves k) (conj_small hv) hz))).congr_deriv ?_
  rw [fourth, stir]
  ring

theorem fourth_along {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : HasDerivAt (fourth a b) (fourth a b z * stir a b a b z) z := by
  refine (((half_along ha hz).fun_mul (half_along (conj_small ha) hz)).fun_mul ((half_along hb hz).fun_mul (half_along (conj_small hb) hz))).congr_deriv ?_
  rw [fourth, stir]
  ring

theorem stir_good {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (a' b' : ℂ) : Good (stir a b a' b') :=
  ((sway_good ha _).add (sway_good (conj_small ha) _)).add ((sway_good hb _).add (sway_good (conj_small hb) _))

theorem fourth_good {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : Good (fourth a b) :=
  ((half_good ha).mul (half_good (conj_small ha))).mul ((half_good hb).mul (half_good (conj_small hb)))

/-- The two kinds of entries. -/
noncomputable def poly (same : Bool) (p q z : ℂ) : ℂ := if same then (1 - p * z) * (1 - q * z) else p * z * (1 - q * z)

/-- Their changes, divided by nothing. -/
noncomputable def polyD (same : Bool) (p q p' q' z : ℂ) : ℂ := if same then -(p' * z) * (1 - q * z) - (1 - p * z) * (q' * z) else p' * z * (1 - q * z) - p * z * (q' * z)
noncomputable def polyZ (same : Bool) (p q z : ℂ) : ℂ := if same then -p * (1 - q * z) - (1 - p * z) * q else p * (1 - q * z) - p * z * q

theorem poly_moves (s : Bool) {p q : ℝ → ℂ} {p' q' : ℂ} (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) (z : ℂ) : HasDerivAt (fun t => poly s (p t) (q t) z) (polyD s (p t) (q t) p' q' z) t := by
  have a : HasDerivAt (fun t => 1 - p t * z) (-(p' * z)) t := by simpa using (hp.mul_const z).const_sub 1
  have b : HasDerivAt (fun t => 1 - q t * z) (-(q' * z)) t := by simpa using (hq.mul_const z).const_sub 1
  cases s <;> simp only [poly, polyD, if_true, Bool.false_eq_true, if_false]
  · exact ((hp.mul_const z).fun_mul b).congr_deriv (by ring)
  · exact (a.fun_mul b).congr_deriv (by ring)

theorem poly_along (s : Bool) (p q z : ℂ) : HasDerivAt (poly s p q) (polyZ s p q z) z := by
  have l : ∀ e : ℂ, HasDerivAt (fun z => 1 - e * z) (-e) z := fun e => by simpa using ((hasDerivAt_id z).const_mul e).const_sub 1
  have m : HasDerivAt (fun z => p * z) p z := by simpa using (hasDerivAt_id z).const_mul p
  cases s <;> simp only [polyZ, if_true, Bool.false_eq_true, if_false]
  · refine (m.fun_mul (l q)).congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [poly])
  · refine ((l p).fun_mul (l q)).congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [poly])

theorem poly_good (s : Bool) (p q p' q' : ℂ) : Good (poly s p q) ∧ Good (polyD s p q p' q') ∧ Good (polyZ s p q) := by
  have go : ∀ {f g : ℂ → ℂ}, (∀ z, f z = g z) → Differentiable ℂ g → Good f := fun e d => by rw [funext e]; exact d.diffContOnCl
  cases s
  · exact ⟨go (g := fun z => p * z * (1 - q * z)) (fun z => by simp [poly]) (by fun_prop), go (g := fun z => p' * z * (1 - q * z) - p * z * (q' * z)) (fun z => by simp [polyD]) (by fun_prop), go (g := fun z => p * (1 - q * z) - p * z * q) (fun z => by simp [polyZ]) (by fun_prop)⟩
  · exact ⟨go (g := fun z => (1 - p * z) * (1 - q * z)) (fun z => by simp [poly]) (by fun_prop), go (g := fun z => -(p' * z) * (1 - q * z) - (1 - p * z) * (q' * z)) (fun z => by simp [polyD]) (by fun_prop), go (g := fun z => -p * (1 - q * z) - (1 - p * z) * q) (fun z => by simp [polyZ]) (by fun_prop)⟩

/-- One entry of the factor, and its changes. -/
noncomputable def cell (s : Bool) (a b p q z : ℂ) : ℂ := fourth a b z * poly s p q z
noncomputable def cellD (s : Bool) (a b p q a' b' p' q' z : ℂ) : ℂ := fourth a b z * (z * stir a b a' b' z * poly s p q z + polyD s p q p' q' z)
noncomputable def cellZ (s : Bool) (a b p q z : ℂ) : ℂ := fourth a b z * (stir a b a b z * poly s p q z + polyZ s p q z)

theorem cell_moves (s : Bool) {p q : ℝ → ℂ} {p' q' : ℂ} (h : HasDerivAt u u' t) (k : HasDerivAt v v' t) (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) (hu : ‖u t‖ < 1) (hv : ‖v t‖ < 1) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun t => cell s (u t) (v t) (p t) (q t) z) (cellD s (u t) (v t) (p t) (q t) u' v' p' q' z) t := by
  refine ((fourth_moves h k hu hv hz).fun_mul (poly_moves s hp hq z)).congr_deriv ?_
  rw [cellD]
  ring

theorem cell_along (s : Bool) {a b : ℂ} (p q : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : HasDerivAt (cell s a b p q) (cellZ s a b p q z) z := by
  refine ((fourth_along ha hb hz).fun_mul (poly_along s p q z)).congr_deriv ?_
  rw [cellZ]
  ring

theorem cell_good (s : Bool) {a b : ℂ} (p q a' b' p' q' : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : Good (cellD s a b p q a' b' p' q') ∧ Good (cellZ s a b p q) := by
  obtain ⟨g1, g2, g3⟩ := poly_good s p q p' q'
  have zg : Good fun z => z := differentiable_id.diffContOnCl
  exact ⟨(fourth_good ha hb).mul (((zg.mul (stir_good ha hb a' b')).mul g1).add g2), (fourth_good ha hb).mul (((stir_good ha hb a b).mul g1).add g3)⟩

/-- The first coefficient of an entry, and that of its change. -/
noncomputable def coef (s : Bool) (a b p q : ℂ) : ℂ := if s then (a + conj a + (b + conj b)) / 2 - p - q else p

theorem cellZ_zero (s : Bool) (a b p q : ℂ) : cellZ s a b p q 0 = coef s a b p q := by
  cases s <;> simp [cellZ, coef, fourth, half_zero, stir, sway, poly, polyZ]
  ring

theorem cellD_head (s : Bool) {a b : ℂ} (p q a' b' p' q' : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : deriv (cellD s a b p q a' b' p' q') 0 = coef s a' b' p' q' := by
  have mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨g1, _, _⟩ := poly_good s p q p' q'
  have d1 := ((fourth_good ha hb).differentiableAt Metric.isOpen_ball mem).hasDerivAt
  have d2 := ((stir_good ha hb a' b').differentiableAt Metric.isOpen_ball mem).hasDerivAt
  have d3 := (g1.differentiableAt Metric.isOpen_ball mem).hasDerivAt
  have l : ∀ e : ℂ, HasDerivAt (fun z => 1 - e * z) (-e) 0 := fun e => by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul e).const_sub 1
  have m : ∀ e : ℂ, HasDerivAt (fun z => e * z) e 0 := fun e => by simpa using (hasDerivAt_id (0 : ℂ)).const_mul e
  have d4 : HasDerivAt (polyD s p q p' q') (if s then -p' - q' else p') 0 := by
    cases s <;> simp only [if_true, Bool.false_eq_true, if_false]
    · refine ((((m p').fun_mul (l q)).fun_sub ((m p).fun_mul (m q'))).congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [polyD])
    · refine ((((m p').fun_neg.fun_mul (l q)).fun_sub ((l p).fun_mul (m q'))).congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [polyD])
  have d := (d1.fun_mul ((((hasDerivAt_id (0 : ℂ)).fun_mul d2).fun_mul d3).fun_add d4)).deriv
  refine Eq.trans d ?_
  cases s <;> simp [coef, fourth, half_zero, stir, sway, poly, polyD]
  ring
end smooth

/-! ### The potential of the turning waves -/

section whirl
open Whirl Twisted
variable {α ν ρ : ℝ}

/-- The coefficients in the entries of the factor. -/
noncomputable def front (α ν ρ τ : ℝ) (x y : Bool) : ℂ := match x, y with
  | false, false => ratio α ν ρ τ * level α ν ρ τ * conj (eye (α + 2 * ν) ρ τ)
  | false, true => ratio α ν ρ τ * tilt α ν ρ τ * eye (α + 2 * ν) ρ τ
  | true, false => ratio α ν ρ τ * conj (tilt α ν ρ τ) * conj (eye (α + 2 * ν) ρ τ)
  | true, true => ratio α ν ρ τ * level α ν ρ τ * eye (α + 2 * ν) ρ τ

noncomputable def side (α ν ρ τ : ℝ) (y : Bool) : ℂ := if y then conj (eye (α + 2 * ν) ρ τ) else eye (α + 2 * ν) ρ τ

theorem lead_cell (α ν ρ τ : ℝ) (z : ℂ) (x y : Bool) : lead α ν ρ τ z x y = cell (x == y) (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (front α ν ρ τ x y) (side α ν ρ τ y) z := by
  cases x <;> cases y <;> simp [lead, cell, front, side, poly]

/-- The potential. -/
noncomputable def pot (α ν ρ τ : ℝ) : Matrix Bool Bool ℂ := fun x y => coef (x == y) (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (front α ν ρ τ x y) (side α ν ρ τ y)

theorem eye_moves {A : ℝ} (A0 : 0 < A) (ρ τ : ℝ) : DifferentiableAt ℝ (fun t => eye A ρ t) τ ∧ DifferentiableAt ℝ (fun r => eye A r τ) ρ := by
  have h : 0 < (A : ℂ).re := by simpa using A0
  have n := Pulses.sum_ne h ρ τ
  constructor
  · have d1 := (Pulses.root_time h ρ τ).differentiableAt
    have d2 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)) τ := Complex.ofRealCLM.differentiableAt
    exact (differentiableAt_const _).div (((differentiableAt_const _).add (d2.mul (differentiableAt_const _))).add d1) n
  · have d1 := (Pulses.root_space h ρ τ).differentiableAt
    have d2 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)) ρ := Complex.ofRealCLM.differentiableAt
    exact ((d2.mul (differentiableAt_const _)).neg).div ((differentiableAt_const _).add d1) n

section path
variable (α0 : 0 < α) (ν0 : 0 < ν) {r s : ℝ → ℝ} {t : ℝ} (r0 : 0 < r t)
  (da : DifferentiableAt ℝ (fun t => eye α (r t) (s t)) t) (db : DifferentiableAt ℝ (fun t => eye (α + 2 * ν) (r t) (s t)) t) (dr : DifferentiableAt ℝ r t)
include α0 ν0 r0 da db

theorem sizes_move : DifferentiableAt ℝ (fun t => ratio α ν (r t) (s t)) t ∧ DifferentiableAt ℝ (fun t => level α ν (r t) (s t)) t := by
  have a := eye_pos α0 r0 (s t)
  have b := eye_pos (A := α + 2 * ν) (by positivity) r0 (s t)
  have na := da.norm ℝ (norm_pos_iff.mp a)
  have nb := db.norm ℝ (norm_pos_iff.mp b)
  exact ⟨na.div nb b.ne', (((nb.pow 2).const_add 1).mul na).div (nb.mul ((na.pow 2).const_add 1)) (by positivity)⟩

include dr in
theorem tilt_moves : DifferentiableAt ℝ (fun t => tilt α ν (r t) (s t)) t := by
  have a := eye_pos α0 r0 (s t)
  have b := eye_pos (A := α + 2 * ν) (by positivity) r0 (s t)
  have co : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f t → DifferentiableAt ℝ (fun t => (f t : ℂ)) t := fun h => Complex.ofRealCLM.differentiableAt.comp t h
  have na := co (da.norm ℝ (norm_pos_iff.mp a))
  have nb := co (db.norm ℝ (norm_pos_iff.mp b))
  have cb := (conj_moves db.hasDerivAt).differentiableAt
  exact ((((differentiableAt_const _).mul na).mul nb)).div ((co dr).mul (cb.sub ((na.pow 2).mul db))) (mul_ne_zero (Complex.ofReal_ne_zero.mpr r0.ne') (tilt_under α0 ν0 r0 (s t)))

include dr in
theorem front_moves (x y : Bool) : DifferentiableAt ℝ (fun t => front α ν (r t) (s t) x y) t ∧ DifferentiableAt ℝ (fun t => side α ν (r t) (s t) y) t ∧ DifferentiableAt ℝ (fun t => place α ν (r t) (s t) x y) t := by
  have co : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f t → DifferentiableAt ℝ (fun t => (f t : ℂ)) t := fun h => Complex.ofRealCLM.differentiableAt.comp t h
  obtain ⟨k, c⟩ := sizes_move α0 ν0 r0 da db
  have k := co k
  have c := co c
  have e := tilt_moves α0 ν0 r0 da db dr
  have cb := (conj_moves db.hasDerivAt).differentiableAt
  have ce := (conj_moves e.hasDerivAt).differentiableAt
  cases x <;> cases y <;> simp only [front, side, place, if_true, Bool.false_eq_true, if_false]
  · exact ⟨(k.mul c).mul cb, db, c⟩
  · exact ⟨(k.mul e).mul db, cb, e⟩
  · exact ⟨(k.mul ce).mul cb, db, ce⟩
  · exact ⟨(k.mul c).mul db, cb, c⟩
end path

theorem coef_moves (s : Bool) {a b p q : ℝ → ℂ} {a' b' p' q' : ℂ} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) : HasDerivAt (fun t => coef s (a t) (b t) (p t) (q t)) (coef s a' b' p' q') t := by
  cases s <;> simp only [coef, if_true, Bool.false_eq_true, if_false]
  · exact hp
  · exact ((((ha.fun_add (conj_moves ha)).fun_add (hb.fun_add (conj_moves hb))).div_const 2).fun_sub hp).fun_sub hq

theorem mold_moves (α0 : 0 < α) (ν0 : 0 < ν) (w : ℝ) (x y : Bool) : DifferentiableAt ℝ (fun w => mold α ν w x y) w := by
  have co : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f w → DifferentiableAt ℝ (fun t => (f t : ℂ)) w := fun h => Complex.ofRealCLM.differentiableAt.comp w h
  have f : ∀ {A : ℝ}, 0 < A → DifferentiableAt ℝ (far A) w := fun {A} A0 => DifferentiableAt.sqrt (by fun_prop) (by positivity)
  have b0 : 0 < α + 2 * ν := by positivity
  have d : DifferentiableAt ℝ (fun w => ((far α w * far (α + 2 * ν) w : ℝ) : ℂ)) w := co ((f α0).mul (f b0))
  have n : ((far α w * far (α + 2 * ν) w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (far_pos α0 w) (far_pos b0 w)).ne'
  have i : DifferentiableAt ℝ (fun w : ℝ => (w : ℂ)) w := Complex.ofRealCLM.differentiableAt
  cases x <;> cases y <;> simp only [mold]
  · exact ((differentiableAt_const _).add (i.pow 2)).div d n
  · exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub (i.mul (differentiableAt_const _)))).div d n
  · exact ((differentiableAt_const _).mul ((differentiableAt_const _).add (i.mul (differentiableAt_const _)))).div d n
  · exact ((differentiableAt_const _).add (i.pow 2)).div d n

/-- **There is a potential for the metric with both polarizations.** The matrix `pot` is the first coefficient of the analytic factor. With the metric `g` at the event one has `g ∂τ K = ∂ρ g` and `ρ g ∂ρ K + g K = ρ ∂τ g`. -/
theorem place_potential (α0 : 0 < α) (ν0 : 0 < ν) (ρ0 : 0 < ρ) (τ : ℝ) : ∃ Kτ Kρ gτ gρ : Matrix Bool Bool ℂ,
    Derives (fun t => pot α ν ρ t) Kτ τ ∧ Derives (fun r => pot α ν r τ) Kρ ρ ∧ Derives (fun t => place α ν ρ t) gτ τ ∧ Derives (fun r => place α ν r τ) gρ ρ
    ∧ place α ν ρ τ * Kτ = gρ ∧ (ρ : ℂ) • (place α ν ρ τ * Kρ) + place α ν ρ τ * pot α ν ρ τ = (ρ : ℂ) • gτ := by
  have b0 : 0 < α + 2 * ν := by positivity
  obtain ⟨aτ, aρ⟩ := eye_moves α0 ρ τ
  obtain ⟨bτ, bρ⟩ := eye_moves b0 ρ τ
  have sa := eye_small (ρ := ρ) α0 τ
  have sb := eye_small (ρ := ρ) b0 τ
  have ft := fun x y => front_moves α0 ν0 (r := fun _ => ρ) (s := fun t => t) (t := τ) ρ0 aτ bτ (differentiableAt_const _) x y
  have fr := fun x y => front_moves α0 ν0 (r := fun r => r) (s := fun _ => τ) (t := ρ) ρ0 aρ bρ differentiableAt_id x y
  let Yτ : ℂ → Matrix Bool Bool ℂ := fun z x y => cellD (x == y) (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (front α ν ρ τ x y) (side α ν ρ τ y) (deriv (fun t => eye α ρ t) τ) (deriv (fun t => eye (α + 2 * ν) ρ t) τ) (deriv (fun t => front α ν ρ t x y) τ) (deriv (fun t => side α ν ρ t y) τ) z
  let Yρ : ℂ → Matrix Bool Bool ℂ := fun z x y => cellD (x == y) (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (front α ν ρ τ x y) (side α ν ρ τ y) (deriv (fun r => eye α r τ) ρ) (deriv (fun r => eye (α + 2 * ν) r τ) ρ) (deriv (fun r => front α ν r τ x y) ρ) (deriv (fun r => side α ν r τ y) ρ) z
  let Yz : ℂ → Matrix Bool Bool ℂ := fun z x y => cellZ (x == y) (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (front α ν ρ τ x y) (side α ν ρ τ y) z
  have h := moves (M := mold α ν) (M' := fun w x y => deriv (fun w => mold α ν w x y) w) (fun w x y => (mold_moves α0 ν0 w x y).hasDerivAt) (g := place α ν) (Y := lead α ν) (X := lag α ν)
    (fun ρ τ ρ0 => whirl_cut α0 ν0 ρ0 τ) (τ := τ) ρ0 (gτ := fun x y => deriv (fun t => place α ν ρ t x y) τ) (gρ := fun x y => deriv (fun r => place α ν r τ x y) ρ) (Yτ := Yτ) (Yρ := Yρ) (Yz := Yz)
    (fun x y => (ft x y).2.2.hasDerivAt) (fun x y => (fr x y).2.2.hasDerivAt)
    (fun z hz x y => by
      simp only [lead_cell]
      exact cell_moves _ aτ.hasDerivAt bτ.hasDerivAt (ft x y).1.hasDerivAt (ft x y).2.1.hasDerivAt sa sb hz)
    (fun z hz x y => by
      simp only [lead_cell]
      exact cell_moves _ aρ.hasDerivAt bρ.hasDerivAt (fr x y).1.hasDerivAt (fr x y).2.1.hasDerivAt sa sb hz)
    (fun z hz x y => by
      simp only [lead_cell]
      exact cell_along _ _ _ sa sb hz)
    (fun x y => (cell_good _ _ _ _ _ _ _ sa sb).1) (fun x y => (cell_good _ _ _ _ _ _ _ sa sb).1) (fun x y => (cell_good _ _ _ 0 0 0 0 sa sb).2)
  refine ⟨head Yτ, head Yρ, _, _, fun x y => ?_, fun x y => ?_, fun x y => (ft x y).2.2.hasDerivAt, fun x y => (fr x y).2.2.hasDerivAt, potential_time h ρ0.ne', ?_⟩
  · refine (coef_moves (x == y) aτ.hasDerivAt bτ.hasDerivAt (ft x y).1.hasDerivAt (ft x y).2.1.hasDerivAt).congr_deriv ?_
    exact (cellD_head _ _ _ _ _ _ _ sa sb).symm
  · refine (coef_moves (x == y) aρ.hasDerivAt bρ.hasDerivAt (fr x y).1.hasDerivAt (fr x y).2.1.hasDerivAt).congr_deriv ?_
    exact (cellD_head _ _ _ _ _ _ _ sa sb).symm
  · have e : Yz 0 = pot α ν ρ τ := by
      ext x y
      exact cellZ_zero _ _ _ _ _
    rw [← e]
    exact potential_space h ρ0.ne'
end whirl

#print axioms Derives.unique
#print axioms Derives.sandwich
#print axioms moves
#print axioms sway_ne
#print axioms sway_good
#print axioms half_moves
#print axioms half_along
#print axioms conj_moves
#print axioms conj_small
#print axioms fourth_moves
#print axioms fourth_along
#print axioms stir_good
#print axioms fourth_good
#print axioms poly_moves
#print axioms poly_along
#print axioms poly_good
#print axioms cell_moves
#print axioms cell_along
#print axioms cell_good
#print axioms cellZ_zero
#print axioms cellD_head
#print axioms lead_cell
#print axioms eye_moves
#print axioms sizes_move
#print axioms tilt_moves
#print axioms front_moves
#print axioms coef_moves
#print axioms mold_moves
#print axioms place_potential
end Derived
