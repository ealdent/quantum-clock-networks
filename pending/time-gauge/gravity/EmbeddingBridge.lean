import EmbeddingAlgebra

/-!
# Agreement with the ADM response and a test of field dependence

The quantum algebra acts before imposing its constraints. Comparing its
coefficients with a reconstructed ADM frame requires vacuum ADM data.
At the bifurcation sphere two actual embeddings with the same V but
different U slopes distinguish the structure function from every fixed shift.
-/

noncomputable section
namespace Schwarzschild.EmbeddingAlgebra
open JetTest Frame NullMetric
open scoped ContDiff

variable {I : Type} [Finite I]

/-- Read off the entire generator bracket, one component at a time. -/
theorem read (m : Mass) (X Y : Smear) (i : I) (b : Bool) (y : (patch I).good) :
    let ψ := coordinate (patch I) (atJet i b 0)
    let j := jet m i y
    let A := X.data (y.val (label i))
    let B := Y.data (y.val (label i))
    (generator m X (generator m Y ψ) - generator m Y (generator m X ψ)).val y =
      ((component b (j.response A B - j.response B A) : ℝ) : ℂ) := by
  dsimp only
  rw [commutator, bracket _ (spacelike m i y.property)]
  simp only [result, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, momentum_coordinate,
    ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rfl

/-- A single sphere with its two-jet fixed, and all higher coordinates free. -/
def sphere (k : Kruskal) (r : ℝ) (tail : Bool → ℕ → ℝ) : Jets Unit
  | (_, none) => r
  | (_, some (false, 0)) => k.U
  | (_, some (true, 0)) => k.V
  | (_, some (false, 1)) => k.Ur
  | (_, some (true, 1)) => k.Vr
  | (_, some (b, n+2)) => tail b n

variable (q : ADM) {a b : ℝ}

theorem sphere_good (s : q.Scales a b) (vac : q.H = 0 ∧ q.D = 0)
    (r : ℝ) (tail : Bool → ℕ → ℝ) :
    sphere (q.kruskal a b) r tail ∈ (patch Unit).good := by
  intro _
  obtain ⟨p, u⟩ := (q.kruskal_iff s).mp vac
  change q.PU a = 0 at p
  change q.PV b = 0 at u
  have l := s.regular.1
  have m := s.mass_pos
  have ha := s.a_pos
  have hb := s.b_pos
  refine ⟨q.inside_domain s, ?_, ?_⟩
  · change (q.kruskal a b).Ur < 0
    simp only [ADM.kruskal, u, mul_zero, sub_zero, neg_mul, neg_div]
    exact neg_neg_of_pos (by positivity)
  · change 0 < (q.kruskal a b).Vr
    simp only [ADM.kruskal, p, mul_zero, add_zero]
    positivity

/-- The metric and its derivatives agree with the fixed-mass null chart. -/
theorem sphere_jet (s : q.Scales a b) (r : ℝ) (tail : Bool → ℕ → ℝ) :
    jet ⟨q.mass, s.mass_pos⟩ () (sphere (q.kruskal a b) r tail) =
      ofKruskal (q.kruskal a b) (tail false 0) (tail true 0) := by
  have hρ : 0 < q.rho := div_pos s.regular.2 (mul_pos (by norm_num) s.mass_pos)
  have eq : product () (sphere (q.kruskal a b) r tail) = -chart q.rho := by
    change (q.kruskal a b).U * (q.kruskal a b).V = -((q.rho - 1) * Real.exp q.rho)
    rw [← q.kruskal_radius s, neg_mul, neg_neg]
  unfold jet point
  rw [eq, w_deriv q.mass hρ, w, neg_neg, radius_chart hρ]
  rfl

/-- The quantum commutator on every coordinate test equals the displacement
given by Frame.adm_bracket on the vacuum ADM chart. -/
theorem adm_read (s : q.Scales a b) (vac : q.H = 0 ∧ q.D = 0)
    (r : ℝ) (tail : Bool → ℕ → ℝ) (X Y : Smear) (c : Bool) :
    let m : Mass := ⟨q.mass, s.mass_pos⟩
    let ψ := coordinate (patch Unit) (atJet () c 0)
    let y : (patch Unit).good := ⟨_, sphere_good q s vac r tail⟩
    let k := q.kruskal a b
    let N := bracketN (X.data r) (Y.data r)
    let S := bracketS q.L (X.data r) (Y.data r)
    (generator m X (generator m Y ψ) - generator m Y (generator m X ψ)).val y =
      ((component c ((S - N / q.L) * k.Ur, (S + N / q.L) * k.Vr) : ℝ) : ℂ) := by
  dsimp only
  rw [read, sphere_jet q s, adm_bracket q s vac]
  rfl

/-- Even with a shared numerical radial length, the two classical
symbols differ off the zero-momentum surface. This identifies which
term the first-order quantum generator leaves out. -/
theorem symbol_gap (k : Kruskal) (L N S p u : ℝ) :
    k.generator L N S p u - ((S - N / L) * k.Ur * p + (S + N / L) * k.Vr * u) =
      -(N / L * 2 * Kruskal.c k.M k.ρ * p * u) := by
  unfold Kruskal.generator
  ring

theorem symbol_ne (k : Kruskal) (S : ℝ) {L N p u : ℝ}
    (m : 0 < k.M) (r : 0 < k.ρ) (l : 0 < L) (n : N ≠ 0) (hp : p ≠ 0) (hu : u ≠ 0) :
    k.generator L N S p u ≠ (S - N / L) * k.Ur * p + (S + N / L) * k.Vr * u := by
  apply sub_ne_zero.mp
  rw [symbol_gap]
  have hc : 0 < Kruskal.c k.M k.ρ := by unfold Kruskal.c; positivity
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (div_ne_zero n l.ne') two_ne_zero) hc.ne') hp) hu)

/-- A genuine smooth family of embeddings U = −c r, V = r. -/
def slope (c : ℝ) : Bool → ℝ → ℝ
  | false => fun r => -c * r
  | true => id

theorem slope_smooth (c : ℝ) (d : Bool) : ContDiff ℝ ∞ (slope c d) := by
  cases d <;> simp only [slope] <;> fun_prop

theorem slope_deriv (c t : ℝ) : deriv (slope c false) t = -c := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-c)).deriv

theorem slope_good {c : ℝ} (hc : 0 < c) (r : I → ℝ) (s : ℝ) :
    sample r (slope c) s ∈ (patch I).good := by
  intro i
  change -c * (r i + s) * (r i + s) < 1 ∧
    deriv (slope c false) (r i + s) < 0 ∧ 0 < deriv id (r i + s)
  rw [slope_deriv, deriv_id]
  refine ⟨?_, neg_neg_of_pos hc, zero_lt_one⟩
  rw [mul_assoc, ← sq]
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
    (sq_nonneg _)) zero_lt_one

def origin (c : ℝ) (hc : 0 < c) : (patch Unit).good := ⟨_, slope_good hc (fun _ => 0) 0⟩

theorem length_at_origin (m : Mass) {c : ℝ} (hc : 0 < c) :
    (point m () (origin c hc)).L ^ 2 = w m 0 * c := by
  rw [Point.length_sq _ (spacelike m () (origin c hc).property)]
  change -w m (-c * (0 + 0) * (0 + 0)) * deriv (slope c false) (0 + 0) *
      deriv id (0 + 0) = _
  simp [slope_deriv]

theorem value_at_origin (m : Mass) {c : ℝ} (hc : 0 < c) :
    let ψ := coordinate (patch Unit) (atJet () true 0)
    (H m unit (H m linear ψ) - H m linear (H m unit ψ)).val (origin c hc) =
      ((1 / (w m 0 * c) : ℝ) : ℂ) := by
  dsimp only
  rw [HH_coordinate, raised, length_at_origin]
  change (((wronskian unit linear).val _ / _ * deriv id (0 + 0) : ℝ) : ℂ) = _
  simp [wronskian, unit, linear]

/-- Even at one fixed radius, no field-independent shift reproduces
the normal-normal commutator on the whole domain. -/
theorem no_fixed_shift (m : Mass) (S : Profile) :
    let ψ := coordinate (patch Unit) (atJet () true 0)
    ∃ c : ℝ, ∃ hc : 0 < c, (H m unit (H m linear ψ) - H m linear (H m unit ψ)).val
      (origin c hc) ≠ (Complex.I • D m S ψ).val (origin c hc) := by
  intro ψ
  by_contra! h
  have fixed (c : ℝ) (hc : 0 < c) :
      (Complex.I • D m S ψ).val (origin c hc) = (S.val 0 : ℂ) := by
    simp only [D, generator, ψ, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul, momentum_coordinate, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    change (((S.val (0 + 0) + (0 : ℝ) / _) * deriv id (0 + 0) : ℝ) : ℂ) = _
    simp
  have const (c : ℝ) (hc : 0 < c) : 1 / (w m 0 * c) = S.val 0 := by
    apply Complex.ofReal_injective
    rw [← value_at_origin m hc, h c hc, fixed]
  have e := (const 1 one_pos).trans (const 2 (by norm_num)).symm
  have pos := w_pos m.property (show (0 : ℝ) < 1 from zero_lt_one)
  field_simp at e
  linarith

#print axioms read
#print axioms sphere_jet
#print axioms adm_read
#print axioms symbol_ne
#print axioms slope_good
#print axioms value_at_origin
#print axioms no_fixed_shift

end Schwarzschild.EmbeddingAlgebra
