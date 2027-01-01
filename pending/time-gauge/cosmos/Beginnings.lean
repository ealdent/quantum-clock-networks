import Seriesexp

/- **One equation without time has many solutions near every point, in a region that does not depend on `K`.**

The files before this one have theorems about every state that solves the equation without time (`Strongweak.Solves`),

`K⁻² ∑ G ∂∂Ψ + 2 i K⁻¹ ∑ b ∂Ψ + K⁻² ∑ a ∂Ψ + (K⁻² r + i K⁻¹ d) Ψ = V Ψ + 2 K⁻¹ h Ψ`.

They do not show that there is such a state. This file does, near a point `q₀`, if the coefficients are given near `q₀` by series of powers (`Near`) and the metric is not zero for one direction `o`, `G q₀ o o ≠ 0`. This is the theorem of Cauchy and Kovalevskaya for this equation, with one addition: the region does not depend on `K`.

**What is proved.** There is a radius `R > 0` such that for every `K > 0` and all series `φ₀`, `φ₁` of finite size at the radius `ρ` of the coefficients there is a state `Ψ` with continuous slopes of first and second order that solves the equation in the ball of radius `R` around `q₀` (the cube `|q i - q₀ i| < R`), is `φ₀` on the plane `q o = q₀ o` and has the slope `φ₁` along `o` there (`begins`). The radius `R` depends only on the coefficients and on `ρ`. It does not depend on `K`, `φ₀` or `φ₁`. The start can be any product of powers times a vector (`begins_power`), for example a constant vector (`begins_const`), or a vector times a wave `exp (i K ∑ k_j (q_j - q₀_j))` (`begins_wave`). So there is a solution that is not zero at `q₀` (`not_zero`), and the solutions with different products of powers at the start are different on the plane. Constants, variables, sums, real multiples, products and the exponential of a multiple of a variable are given by series of powers (`near_const`, `near_coord`, `near_add`, `near_smul`, `near_sub`, `near_sum`, `near_mul`, `near_exp`). The file `Twoplaces` uses this for a model of two places.

Why the region does not depend on `K`: in the size of a series that is used (`Seriessize.big`) a factor `K` is counted like a slope in one more direction. So `K² V`, `K b ∂` and `∂∂` are terms of the same order, and the bound for the equation turned into `u = Φ - I I (law u)` has no `K` in it (`Seriesstep.half`).

**What this does not show.** Only a region near one point is treated, and `R` can be small. Nothing is said about the size of the state away from the start: the bound that the proof gives grows like an exponential of `K`. It is not shown that the state is the only one with this start. The coefficients must be given by series of powers of finite size (`Near`); smooth coefficients are not enough for this proof, and it is not shown here that every analytic function of Mathlib (`AnalyticAt`) is of this kind. Quotients and roots of such series are not treated. Nothing is said about one equation for each place: this is one equation for all variables together. -/
namespace Beginnings
open scoped ENNReal
open Seriessize Seriesstep Seriesvalue Seriesequation Seriesexp Movingwave Strongweak

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A function that is given near `q₀` by a series of powers** of finite size at the radius `ρ`: `f (q₀ + x) = ∑ xᵝ c β` for `|x i| < ρ`, and `∑ ‖c β‖ ρ^|β|` is finite. -/
def Near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (ι → ℝ) → F) (q₀ : ι → ℝ) (ρ : ℝ) : Prop :=
  ∃ c : (ι →₀ ℕ) → F, size ρ c ≠ ⊤ ∧ ∀ x : ι → ℝ, ‖x‖ < ρ → f (q₀ + x) = val c x

/-! ### The series of operators of the equation without time -/

/-- The series of operators at two steps: the metric over its value `g₀` at the start, without the constant one at the pair of `o` with itself; the shift; minus the potential. -/
noncomputable def cA (o : ι) (g₀ : ℝ) (Gs : ι → ι → (ι →₀ ℕ) → ℝ) (bs : ι → (ι →₀ ℕ) → ℝ) (Vs : (ι →₀ ℕ) → ℝ) : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W
  | some i, some j => ten (g₀⁻¹ • Gs i j + (-eo o i j) • unit) 1
  | some i, none => ten ((2 * g₀⁻¹) • bs i) J
  | none, some _ => 0
  | none, none => ten ((-g₀⁻¹) • Vs) 1

/-- The series of operators at one step. -/
noncomputable def cB (g₀ : ℝ) (as : ι → (ι →₀ ℕ) → ℝ) (ds : (ι →₀ ℕ) → ℝ) (hs : (ι →₀ ℕ) → W →L[ℂ] W) : Option ι → (ι →₀ ℕ) → W →L[ℝ] W
  | some i => ten (g₀⁻¹ • as i) 1
  | none => ten (g₀⁻¹ • ds) J + (-2 * g₀⁻¹) • re hs

/-- The series of operators at no step. -/
noncomputable def cR (g₀ : ℝ) (rs : (ι →₀ ℕ) → ℝ) : (ι →₀ ℕ) → W →L[ℝ] W := ten (g₀⁻¹ • rs) 1

section
variable {o : ι} {g₀ : ℝ} {Gs : ι → ι → (ι →₀ ℕ) → ℝ} {bs as : ι → (ι →₀ ℕ) → ℝ} {rs ds Vs : (ι →₀ ℕ) → ℝ} {hs : (ι →₀ ℕ) → W →L[ℂ] W} {r : ℝ}

theorem fin_cA (sG : ∀ i j, size r (Gs i j) ≠ ⊤) (sb : ∀ i, size r (bs i) ≠ ⊤) (sV : size r Vs ≠ ⊤) (c c' : Option ι) : size r (cA (W := W) o g₀ Gs bs Vs c c') ≠ ⊤ := by
  rcases c with _ | i <;> rcases c' with _ | j
  · exact fin_ten (fin_smul _ sV) _
  · exact fin_zero r
  · exact fin_ten (fin_smul _ (sb i)) _
  · exact fin_ten (fin_add (fin_smul _ (sG i j)) (fin_smul _ (fin_unit r))) _

omit [DecidableEq ι] in
theorem fin_cB (sa : ∀ i, size r (as i) ≠ ⊤) (sd : size r ds ≠ ⊤) (sh : size r hs ≠ ⊤) (c : Option ι) : size r (cB g₀ as ds hs c) ≠ ⊤ := by
  rcases c with _ | i
  · exact fin_add (fin_ten (fin_smul _ sd) _) (fin_smul _ (fin_re sh))
  · exact fin_ten (fin_smul _ (sa i)) _

variable [CompleteSpace W] (hr : 0 ≤ r) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r)
include hr hx

omit [CompleteSpace W] in
theorem vA11 (sG : ∀ i j, size r (Gs i j) ≠ ⊤) (i j : ι) (w : W) : val (cA o g₀ Gs bs Vs (some i) (some j)) x w = (g₀ : ℂ)⁻¹ • ((val (Gs i j) x : ℝ) : ℂ) • w - ((eo o i j : ℝ) : ℂ) • w := by
  have e : cA (W := W) o g₀ Gs bs Vs (some i) (some j) = ten (g₀⁻¹ • Gs i j + (-eo o i j) • unit) 1 := rfl
  rw [e, val_ten hr (fin_add (fin_smul _ (sG i j)) (fin_smul _ (fin_unit r))) _ hx, val_add hr (fin_smul _ (sG i j)) (fin_smul _ (fin_unit r)) hx, val_smul, val_smul, val_unit, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, rc]
  simp only [smul_eq_mul]
  push_cast
  module

omit [CompleteSpace W] in
theorem vA10 (sb : ∀ i, size r (bs i) ≠ ⊤) (i : ι) (w : W) : val (cA o g₀ Gs bs Vs (some i) none) x w = (2 * (g₀ : ℂ)⁻¹) • (Complex.I • ((val (bs i) x : ℝ) : ℂ) • w) := by
  have e : cA (W := W) o g₀ Gs bs Vs (some i) none = ten ((2 * g₀⁻¹) • bs i) J := rfl
  rw [e, val_ten hr (fin_smul _ (sb i)) _ hx, val_smul, ContinuousLinearMap.smul_apply, J_apply, rc]
  simp only [smul_eq_mul]
  push_cast
  module

omit [CompleteSpace W] hr hx in
theorem vA01 (j : ι) (w : W) : val (cA o g₀ Gs bs Vs none (some j)) x w = 0 := by
  have e : cA (W := W) o g₀ Gs bs Vs none (some j) = 0 := rfl
  rw [e, val_zero_series, ContinuousLinearMap.zero_apply]

omit [CompleteSpace W] in
theorem vA00 (sV : size r Vs ≠ ⊤) (w : W) : val (cA o g₀ Gs bs Vs none none) x w = (-(g₀ : ℂ)⁻¹ * ((val Vs x : ℝ) : ℂ)) • w := by
  have e : cA (W := W) o g₀ Gs bs Vs none none = ten ((-g₀⁻¹) • Vs) 1 := rfl
  rw [e, val_ten hr (fin_smul _ sV) _ hx, val_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, rc]
  simp only [smul_eq_mul]
  push_cast
  module

omit [DecidableEq ι] [CompleteSpace W] in
theorem vB1 (sa : ∀ i, size r (as i) ≠ ⊤) (i : ι) (w : W) : val (cB g₀ as ds hs (some i)) x w = (g₀ : ℂ)⁻¹ • ((val (as i) x : ℝ) : ℂ) • w := by
  have e : cB g₀ as ds hs (some i) = ten (g₀⁻¹ • as i) 1 := rfl
  rw [e, val_ten hr (fin_smul _ (sa i)) _ hx, val_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, rc]
  simp only [smul_eq_mul]
  push_cast
  module

omit [DecidableEq ι] in
theorem vB0 (sd : size r ds ≠ ⊤) (sh : size r hs ≠ ⊤) (w : W) : val (cB g₀ as ds hs none) x w = ((g₀ : ℂ)⁻¹ * ((val ds x : ℝ) : ℂ)) • (Complex.I • w) + (-2 * (g₀ : ℂ)⁻¹) • val hs x w := by
  have e : cB g₀ as ds hs none = ten (g₀⁻¹ • ds) J + (-2 * g₀⁻¹) • re hs := rfl
  rw [e, val_add hr (fin_ten (fin_smul _ sd) J) (fin_smul _ (fin_re sh)) hx, val_ten hr (fin_smul _ sd) _ hx, val_smul, val_smul, val_re hr sh hx, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, J_apply,
    ContinuousLinearMap.coe_restrictScalars', rc, rc]
  simp only [smul_eq_mul]
  push_cast
  module

omit [DecidableEq ι] [CompleteSpace W] in
theorem vR (sr : size r rs ≠ ⊤) (w : W) : val (cR g₀ rs) x w = ((g₀ : ℂ)⁻¹ * ((val rs x : ℝ) : ℂ)) • w := by
  rw [cR, val_ten hr (fin_smul _ sr) _ hx, val_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, rc]
  simp only [smul_eq_mul]
  push_cast
  module

/-- **The equation for the series gives the equation without time at the point.** -/
theorem point {K ρ₁ ρ₂ : ℝ} (hg : g₀ ≠ 0) (hK : K ≠ 0) (h1 : r < ρ₁) (h2 : ρ₁ < ρ₂) (sG : ∀ i j, size r (Gs i j) ≠ ⊤) (sb : ∀ i, size r (bs i) ≠ ⊤) (sa : ∀ i, size r (as i) ≠ ⊤) (sr : size r rs ≠ ⊤) (sd : size r ds ≠ ⊤) (sV : size r Vs ≠ ⊤) (sh : size r hs ≠ ⊤)
    {u : (ι →₀ ℕ) → W} (hu : size ρ₂ u ≠ ⊤) (eq : D o (D o u) + law K (cA o g₀ Gs bs Vs) (cB g₀ as ds hs) (cR g₀ rs) u = 0) :
    (K : ℂ)⁻¹ ^ 2 • ∑ i, ∑ j, ((val (Gs i j) x : ℝ) : ℂ) • val (D j (D i u)) x + (2 * Complex.I * (K : ℂ)⁻¹) • ∑ i, ((val (bs i) x : ℝ) : ℂ) • val (D i u) x + (K : ℂ)⁻¹ ^ 2 • ∑ i, ((val (as i) x : ℝ) : ℂ) • val (D i u) x
      + ((K : ℂ)⁻¹ ^ 2 * ((val rs x : ℝ) : ℂ) + Complex.I * (K : ℂ)⁻¹ * ((val ds x : ℝ) : ℂ)) • val u x = ((val Vs x : ℝ) : ℂ) • val u x + (2 * (K : ℂ)⁻¹) • val hs x (val u x) := by
  have fA : ∀ c c', size r (cA (W := W) o g₀ Gs bs Vs c c') ≠ ⊤ := fin_cA sG sb sV
  have fB : ∀ c, size r (cB g₀ as ds hs c) ≠ ⊤ := fin_cB sa sd sh
  have fR : size r (cR (W := W) g₀ rs) ≠ ⊤ := fin_ten (fin_smul _ sr) _
  have u1 : ∀ i, size ρ₁ (D i u) ≠ ⊤ := fun i => fin_D (hr.trans h1.le) h2 i hu
  have u2 : ∀ i j, size r (D j (D i u)) ≠ ⊤ := fun i j => fin_D hr h1 j (u1 i)
  have e := congrArg (fun v => val v x) eq
  simp only at e
  rw [val_add hr (u2 o o) (fin_law hr h1 h2 K fA fB fR hu) hx, val_law hr h1 h2 K fA fB fR hu hx, val_zero_series] at e
  have p0 : val (dd K none u) x = (K : ℂ) • val u x := by
    show val (K • u) x = _
    rw [val_smul, rc]
  have p00 : val (dd K none (dd K none u)) x = (K : ℂ) • (K : ℂ) • val u x := by
    show val (K • K • u) x = _
    rw [val_smul, val_smul, rc, rc]
  have p10 : ∀ i, val (dd K none (dd K (some i) u)) x = (K : ℂ) • val (D i u) x := fun i => by
    show val (K • D i u) x = _
    rw [val_smul, rc]
  have p11 : ∀ i j, val (dd K (some j) (dd K (some i) u)) x = val (D j (D i u)) x := fun i j => rfl
  have p1 : ∀ i, val (dd K (some i) u) x = val (D i u) x := fun i => rfl
  have T1 : ∑ c, ∑ c', val (cA o g₀ Gs bs Vs c c') x (val (dd K c' (dd K c u)) x) = (-(g₀ : ℂ)⁻¹ * ((val Vs x : ℝ) : ℂ)) • ((K : ℂ) • (K : ℂ) • val u x)
      + ((2 * (g₀ : ℂ)⁻¹) • (Complex.I • (K : ℂ) • ∑ i, ((val (bs i) x : ℝ) : ℂ) • val (D i u) x) + ((g₀ : ℂ)⁻¹ • ∑ i, ∑ j, ((val (Gs i j) x : ℝ) : ℂ) • val (D j (D i u)) x - val (D o (D o u)) x)) := by
    simp only [Fintype.sum_option]
    rw [vA00 hr hx sV, p00, Finset.sum_eq_zero (fun j _ => vA01 j _), add_zero, Finset.sum_add_distrib]
    congr 2
    · simp only [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [vA10 hr hx sb, p10]; module
    · rw [← sum_eo o (fun i j => val (D j (D i u)) x), Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [p11, vA11 hr hx sG]
  have T2 : ∑ c, val (cB g₀ as ds hs c) x (val (dd K c u) x) = (((g₀ : ℂ)⁻¹ * ((val ds x : ℝ) : ℂ)) • (Complex.I • (K : ℂ) • val u x) + (-2 * (g₀ : ℂ)⁻¹) • ((K : ℂ) • val hs x (val u x)))
      + (g₀ : ℂ)⁻¹ • ∑ i, ((val (as i) x : ℝ) : ℂ) • val (D i u) x := by
    rw [Fintype.sum_option, vB0 hr hx sd sh, p0, map_smul, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [p1, vB1 hr hx sa]
  rw [T1, T2, vR hr hx sr] at e
  exact tidy hg hK _ _ _ _ _ _ e
end

/-! ### The state and its slopes -/

omit [DecidableEq ι] in
/-- A series gives a continuous function on the ball. -/
theorem cont_ball [CompleteSpace W] {R : ℝ} (hR : 0 ≤ R) {v : (ι →₀ ℕ) → W} (hv : size R v ≠ ⊤) (q₀ : ι → ℝ) : ContinuousOn (fun q => val v (q - q₀)) (Metric.ball q₀ R) :=
  (val_cont hR hv).comp (continuous_id.sub continuous_const).continuousOn fun q hq i => by
    have : ‖q - q₀‖ < R := mem_ball_iff_norm.mp hq
    exact (norm_le_pi_norm (q - q₀) i).trans this.le

/-- A series gives a function with slopes on the ball. -/
theorem slope_ball [CompleteSpace W] {R ρ : ℝ} (h : R ≤ ρ) {v : (ι →₀ ℕ) → W} (hv : size ρ v ≠ ⊤) (q₀ : ι → ℝ) (i : ι) : SlopeOn (Metric.ball q₀ R) (along i) (fun q => val v (q - q₀)) fun q => val (D i v) (q - q₀) := fun q hq => by
  have : ‖q - q₀‖ < ρ := (mem_ball_iff_norm.mp hq).trans_le h
  simpa only [add_sub_right_comm] using val_slope hv i this

omit [DecidableEq ι] in
/-- On the plane through the start only the terms with the power zero of `o` count. -/
theorem on_plane {o : ι} {u φ : (ι →₀ ℕ) → W} (h : ∀ β, β o = 0 → u β = φ β) {x : ι → ℝ} (hx : x o = 0) : val u x = val φ x :=
  tsum_congr fun β => by
    by_cases hβ : β o = 0
    · rw [h β hβ]
    · have : mon x β = 0 := Finset.prod_eq_zero (Finset.mem_univ o) (by rw [hx, zero_pow hβ])
      rw [this, zero_smul, zero_smul]

omit [DecidableEq ι] in
/-- A finite size at a radius is a finite size at every smaller radius. -/
theorem fin_mono {F : Type*} [NormedAddCommGroup F] {r ρ : ℝ} (hr : 0 ≤ r) (h : r ≤ ρ) {c : (ι →₀ ℕ) → F} (hc : size ρ c ≠ ⊤) : size r c ≠ ⊤ :=
  ne_top_of_le_ne_top hc (size_mono hr h c)

omit [Fintype ι] in
/-- The series at two slopes along `o` has no constant part. -/
theorem cA_zero {o : ι} {Gs : ι → ι → (ι →₀ ℕ) → ℝ} (bs : ι → (ι →₀ ℕ) → ℝ) (Vs : (ι →₀ ℕ) → ℝ) (hg : Gs o o 0 ≠ 0) : cA (W := W) o (Gs o o 0) Gs bs Vs (some o) (some o) 0 = 0 := by
  have : ((Gs o o 0)⁻¹ • Gs o o + (-eo o o o) • unit : (ι →₀ ℕ) → ℝ) 0 = 0 := by
    simp [eo, unit, inv_mul_cancel₀ hg]
  show ((Gs o o 0)⁻¹ • Gs o o + (-eo o o o) • unit : (ι →₀ ℕ) → ℝ) 0 • (1 : W →L[ℝ] W) = 0
  rw [this, zero_smul]

/-- **A series that solves the equation for series gives a state that solves the equation without time** in a ball whose radius is smaller than the radius of the series and of the coefficients. -/
theorem state [CompleteSpace W] (o : ι) {q₀ : ι → ℝ} {ρ σ R K : ℝ} (R0 : 0 ≤ R) (Rσ : R < σ) (Rρ : R < ρ) (hK : K ≠ 0) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W}
    {Gs : ι → ι → (ι →₀ ℕ) → ℝ} {bs as : ι → (ι →₀ ℕ) → ℝ} {rs ds Vs : (ι →₀ ℕ) → ℝ} {hs : (ι →₀ ℕ) → W →L[ℂ] W}
    (sG : ∀ i j, size ρ (Gs i j) ≠ ⊤) (sb : ∀ i, size ρ (bs i) ≠ ⊤) (sa : ∀ i, size ρ (as i) ≠ ⊤) (sr : size ρ rs ≠ ⊤) (sd : size ρ ds ≠ ⊤) (sV : size ρ Vs ≠ ⊤) (sh : size ρ hs ≠ ⊤)
    (vG : ∀ i j, ∀ x : ι → ℝ, ‖x‖ < ρ → G (q₀ + x) i j = val (Gs i j) x) (vb : ∀ i, ∀ x : ι → ℝ, ‖x‖ < ρ → b (q₀ + x) i = val (bs i) x) (va : ∀ i, ∀ x : ι → ℝ, ‖x‖ < ρ → a (q₀ + x) i = val (as i) x)
    (vr : ∀ x : ι → ℝ, ‖x‖ < ρ → r (q₀ + x) = val rs x) (vd : ∀ x : ι → ℝ, ‖x‖ < ρ → d (q₀ + x) = val ds x) (vV : ∀ x : ι → ℝ, ‖x‖ < ρ → V (q₀ + x) = val Vs x) (vh : ∀ x : ι → ℝ, ‖x‖ < ρ → h (q₀ + x) = val hs x)
    (hg : Gs o o 0 ≠ 0) {u : (ι →₀ ℕ) → W} (hu : size σ u ≠ ⊤) (eq : D o (D o u) + law K (cA o (Gs o o 0) Gs bs Vs) (cB (Gs o o 0) as ds hs) (cR (Gs o o 0) rs) u = 0) :
    Solves (Metric.ball q₀ R) K G b a r d V h (fun q => val u (q - q₀)) (fun i q => val (D i u) (q - q₀)) fun i j q => val (D j (D i u)) (q - q₀) := by
  have h1 : R < (R + σ) / 2 := by linarith
  have h2 : (R + σ) / 2 < σ := by linarith
  have u0 : size R u ≠ ⊤ := ne_top_of_le_ne_top hu (size_mono R0 Rσ.le u)
  have u1 : ∀ i, size ((R + σ) / 2) (D i u) ≠ ⊤ := fun i => fin_D (R0.trans h1.le) h2 i hu
  have u1' : ∀ i, size R (D i u) ≠ ⊤ := fun i => ne_top_of_le_ne_top (u1 i) (size_mono R0 h1.le _)
  have u2 : ∀ i j, size R (D j (D i u)) ≠ ⊤ := fun i j => fin_D R0 h1 j (u1 i)
  refine { cont := cont_ball R0 u0 q₀, cont₁ := fun i => cont_ball R0 (u1' i) q₀, cont₂ := fun i j => cont_ball R0 (u2 i j) q₀, slope := fun i => slope_ball Rσ.le hu q₀ i, slope₁ := fun i j => slope_ball h1.le (u1 i) q₀ j, equation := fun q hq => ?_ }
  have xR : ‖q - q₀‖ < R := mem_ball_iff_norm.mp hq
  have xρ : ‖q - q₀‖ < ρ := xR.trans Rρ
  have e := point (o := o) R0 (fun i => (norm_le_pi_norm (q - q₀) i).trans xR.le) hg hK h1 h2 (fun i j => fin_mono R0 Rρ.le (sG i j)) (fun i => fin_mono R0 Rρ.le (sb i)) (fun i => fin_mono R0 Rρ.le (sa i)) (fin_mono R0 Rρ.le sr) (fin_mono R0 Rρ.le sd) (fin_mono R0 Rρ.le sV) (fin_mono R0 Rρ.le sh) hu eq
  have c : q₀ + (q - q₀) = q := add_sub_cancel q₀ q
  have eG : ∀ i j, G q i j = val (Gs i j) (q - q₀) := fun i j => by rw [← vG i j _ xρ, c]
  have eb : ∀ i, b q i = val (bs i) (q - q₀) := fun i => by rw [← vb i _ xρ, c]
  have ea : ∀ i, a q i = val (as i) (q - q₀) := fun i => by rw [← va i _ xρ, c]
  have er : r q = val rs (q - q₀) := by rw [← vr _ xρ, c]
  have ed : d q = val ds (q - q₀) := by rw [← vd _ xρ, c]
  have eV : V q = val Vs (q - q₀) := by rw [← vV _ xρ, c]
  have eh : h q = val hs (q - q₀) := by rw [← vh _ xρ, c]
  simp only [eG, eb, ea, er, ed, eV, eh]
  exact e

/-- **There are states that solve the equation without time near `q₀`, in a region that does not depend on `K`.** The coefficients are given near `q₀` by series of powers of finite size at the radius `ρ`, and the metric is not zero for the direction `o` at `q₀`. Then there is a radius `R > 0` such that for every `K > 0` and all series `φ₀`, `φ₁` of finite size at the radius `ρ` a state solves the equation in the ball of radius `R` around `q₀`, is the function of `φ₀` on the plane `q o = q₀ o` and has the slope along `o` given by `φ₁` there. -/
theorem begins [CompleteSpace W] (o : ι) {q₀ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W}
    (hG : ∀ i j, Near (fun q => G q i j) q₀ ρ) (hb : ∀ i, Near (fun q => b q i) q₀ ρ) (ha : ∀ i, Near (fun q => a q i) q₀ ρ) (hr : Near r q₀ ρ) (hd : Near d q₀ ρ) (hV : Near V q₀ ρ) (hh : Near h q₀ ρ) (G₀ : G q₀ o o ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∀ φ₀ φ₁ : (ι →₀ ℕ) → W, size ρ φ₀ ≠ ⊤ → size ρ φ₁ ≠ ⊤ →
      ∃ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (Ψ₂ : ι → ι → (ι → ℝ) → W), Solves (Metric.ball q₀ R) K G b a r d V h Ψ Ψ₁ Ψ₂ ∧
        ∀ q ∈ Metric.ball q₀ R, q o = q₀ o → Ψ q = val φ₀ (q - q₀) ∧ Ψ₁ o q = val φ₁ (q - q₀) := by
  choose Gs sG vG using hG
  choose bs sb vb using hb
  choose as sa va using ha
  obtain ⟨rs, sr, vr⟩ := hr
  obtain ⟨ds, sd, vd⟩ := hd
  obtain ⟨Vs, sV, vV⟩ := hV
  obtain ⟨hs, sh, vh⟩ := hh
  have hg : Gs o o 0 ≠ 0 := by
    have := vG o o 0 (by simpa using hρ)
    rw [add_zero, val_zero] at this
    rwa [← this]
  obtain ⟨σ, hσ, H⟩ := core o hρ (cA (W := W) o (Gs o o 0) Gs bs Vs) (cB (Gs o o 0) as ds hs) (cR (Gs o o 0) rs) (fin_cA sG sb sV) (fin_cB sa sd sh) (fin_ten (fin_smul _ sr) _) (cA_zero bs Vs hg)
  have hm : 0 < min σ ρ := lt_min hσ hρ
  have Rσ : min σ ρ / 2 < σ := by have := min_le_left σ ρ; linarith
  have Rρ : min σ ρ / 2 < ρ := by have := min_le_right σ ρ; linarith
  refine ⟨min σ ρ / 2, by positivity, fun K hK φ₀ φ₁ h₀ h₁ => ?_⟩
  obtain ⟨u, hu, eq, dat⟩ := H K hK.le φ₀ φ₁ h₀ h₁
  refine ⟨_, _, _, state o (by positivity) Rσ Rρ hK.ne' sG sb sa sr sd sV sh vG vb va vr vd vV vh hg hu eq, fun q hq ho => ?_⟩
  have xo : (q - q₀) o = 0 := by rw [Pi.sub_apply, ho, sub_self]
  exact ⟨on_plane (fun β hβ => (dat β hβ).1) xo, on_plane (fun β hβ => (dat β hβ).2) xo⟩

/-! ### Starts that are products of powers -/

/-- The series with one term: the vector `w` at the power `γ`. -/
def one {F : Type*} [Zero F] (γ : ι →₀ ℕ) (w : F) : (ι →₀ ℕ) → F := fun β => if β = γ then w else 0

theorem val_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (γ : ι →₀ ℕ) (w : F) (x : ι → ℝ) : val (one γ w) x = mon x γ • w := by
  unfold val
  rw [tsum_eq_single γ fun β hβ => by rw [one, if_neg hβ, smul_zero], one, if_pos rfl]

theorem fin_one {F : Type*} [NormedAddCommGroup F] (r : ℝ) (γ : ι →₀ ℕ) (w : F) : size r (one γ w) ≠ ⊤ := by
  unfold size
  rw [tsum_eq_single γ fun β hβ => by rw [one, if_neg hβ, enorm_zero, mul_zero]]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-- **A solution for every start that is a product of powers times a vector.** The radius is the same for all `K > 0`, all powers and all vectors. Solutions with different powers `γ₀` (with the power zero of `o`) at the start are different on the plane, so there are infinitely many solutions of which no finite sum with factors is zero. -/
theorem begins_power [CompleteSpace W] (o : ι) {q₀ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W}
    (hG : ∀ i j, Near (fun q => G q i j) q₀ ρ) (hb : ∀ i, Near (fun q => b q i) q₀ ρ) (ha : ∀ i, Near (fun q => a q i) q₀ ρ) (hr : Near r q₀ ρ) (hd : Near d q₀ ρ) (hV : Near V q₀ ρ) (hh : Near h q₀ ρ) (G₀ : G q₀ o o ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∀ (γ₀ γ₁ : ι →₀ ℕ) (w₀ w₁ : W),
      ∃ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (Ψ₂ : ι → ι → (ι → ℝ) → W), Solves (Metric.ball q₀ R) K G b a r d V h Ψ Ψ₁ Ψ₂ ∧
        ∀ q ∈ Metric.ball q₀ R, q o = q₀ o → Ψ q = mon (q - q₀) γ₀ • w₀ ∧ Ψ₁ o q = mon (q - q₀) γ₁ • w₁ := by
  obtain ⟨R, hR, H⟩ := begins o hρ hG hb ha hr hd hV hh G₀
  refine ⟨R, hR, fun K hK γ₀ γ₁ w₀ w₁ => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, s, dat⟩ := H K hK (one γ₀ w₀) (one γ₁ w₁) (fin_one ρ γ₀ w₀) (fin_one ρ γ₁ w₁)
  exact ⟨Ψ, Ψ₁, Ψ₂, s, fun q hq ho => by rw [← val_one, ← val_one]; exact dat q hq ho⟩

/-- **A solution for every constant start.** On the plane `q o = q₀ o` the state is the vector `w₀` and its slope along `o` is the vector `w₁`. -/
theorem begins_const [CompleteSpace W] (o : ι) {q₀ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W}
    (hG : ∀ i j, Near (fun q => G q i j) q₀ ρ) (hb : ∀ i, Near (fun q => b q i) q₀ ρ) (ha : ∀ i, Near (fun q => a q i) q₀ ρ) (hr : Near r q₀ ρ) (hd : Near d q₀ ρ) (hV : Near V q₀ ρ) (hh : Near h q₀ ρ) (G₀ : G q₀ o o ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∀ w₀ w₁ : W,
      ∃ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (Ψ₂ : ι → ι → (ι → ℝ) → W), Solves (Metric.ball q₀ R) K G b a r d V h Ψ Ψ₁ Ψ₂ ∧
        ∀ q ∈ Metric.ball q₀ R, q o = q₀ o → Ψ q = w₀ ∧ Ψ₁ o q = w₁ := by
  obtain ⟨R, hR, H⟩ := begins_power o hρ hG hb ha hr hd hV hh G₀
  refine ⟨R, hR, fun K hK w₀ w₁ => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, s, dat⟩ := H K hK 0 0 w₀ w₁
  refine ⟨Ψ, Ψ₁, Ψ₂, s, fun q hq ho => ?_⟩
  have := dat q hq ho
  simpa [mon] using this

/-- **The equation without time has a solution that is not zero**, in the same region for every `K > 0`. -/
theorem not_zero [CompleteSpace W] [Nontrivial W] (o : ι) {q₀ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W}
    (hG : ∀ i j, Near (fun q => G q i j) q₀ ρ) (hb : ∀ i, Near (fun q => b q i) q₀ ρ) (ha : ∀ i, Near (fun q => a q i) q₀ ρ) (hr : Near r q₀ ρ) (hd : Near d q₀ ρ) (hV : Near V q₀ ρ) (hh : Near h q₀ ρ) (G₀ : G q₀ o o ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∃ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (Ψ₂ : ι → ι → (ι → ℝ) → W), Solves (Metric.ball q₀ R) K G b a r d V h Ψ Ψ₁ Ψ₂ ∧ Ψ q₀ ≠ 0 := by
  obtain ⟨R, hR, H⟩ := begins_const o hρ hG hb ha hr hd hV hh G₀
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine ⟨R, hR, fun K hK => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, s, dat⟩ := H K hK w 0
  exact ⟨Ψ, Ψ₁, Ψ₂, s, by rw [(dat q₀ (Metric.mem_ball_self hR) rfl).1]; exact hw⟩

/-! ### Starts that are waves -/

/-- **A solution for every start that is a vector times a wave** `exp (i K ∑ k_j (q_j - q₀_j))`. On the plane `q o = q₀ o` the state is `w₀` times the wave of `k₀` and its slope along `o` is `w₁` times the wave of `k₁`. The radius is the same for all `K > 0`, all `k₀`, `k₁` and all vectors. -/
theorem begins_wave [CompleteSpace W] (o : ι) {q₀ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W}
    (hG : ∀ i j, Near (fun q => G q i j) q₀ ρ) (hb : ∀ i, Near (fun q => b q i) q₀ ρ) (ha : ∀ i, Near (fun q => a q i) q₀ ρ) (hr : Near r q₀ ρ) (hd : Near d q₀ ρ) (hV : Near V q₀ ρ) (hh : Near h q₀ ρ) (G₀ : G q₀ o o ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∀ (k₀ k₁ : ι → ℝ) (w₀ w₁ : W),
      ∃ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (Ψ₂ : ι → ι → (ι → ℝ) → W), Solves (Metric.ball q₀ R) K G b a r d V h Ψ Ψ₁ Ψ₂ ∧
        ∀ q ∈ Metric.ball q₀ R, q o = q₀ o → Ψ q = Complex.exp (∑ j, Complex.I * K * k₀ j * ((q j - q₀ j : ℝ) : ℂ)) • w₀ ∧ Ψ₁ o q = Complex.exp (∑ j, Complex.I * K * k₁ j * ((q j - q₀ j : ℝ) : ℂ)) • w₁ := by
  obtain ⟨R, hR, H⟩ := begins o hρ hG hb ha hr hd hV hh G₀
  refine ⟨R, hR, fun K hK k₀ k₁ w₀ w₁ => ?_⟩
  have hm : 0 ≤ max ρ R := hρ.le.trans (le_max_left _ _)
  obtain ⟨u₀, f₀, v₀⟩ := wave_series hm (fun j => Complex.I * K * k₀ j) w₀ Finset.univ
  obtain ⟨u₁, f₁, v₁⟩ := wave_series hm (fun j => Complex.I * K * k₁ j) w₁ Finset.univ
  obtain ⟨Ψ, Ψ₁, Ψ₂, s, dat⟩ := H K hK u₀ u₁ (fin_mono hρ.le (le_max_left _ _) f₀) (fin_mono hρ.le (le_max_left _ _) f₁)
  refine ⟨Ψ, Ψ₁, Ψ₂, s, fun q hq ho => ?_⟩
  have hx : ∀ i, |(q - q₀) i| ≤ max ρ R := fun i =>
    ((norm_le_pi_norm (q - q₀) i).trans (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hq).le)).trans (le_max_right _ _)
  rw [(dat q hq ho).1, (dat q hq ho).2, v₀ _ hx, v₁ _ hx]
  exact ⟨rfl, rfl⟩

/-! ### Functions that are given by series of powers -/

omit [DecidableEq ι] in
theorem abs_le_of_norm {x : ι → ℝ} {ρ : ℝ} (h : ‖x‖ < ρ) (i : ι) : |x i| ≤ ρ := (norm_le_pi_norm x i).trans h.le

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q₀ : ι → ℝ} {ρ : ℝ}

/-- A constant is given by a series of powers. -/
theorem near_const (c : F) (q₀ : ι → ℝ) (ρ : ℝ) : Near (fun _ : ι → ℝ => c) q₀ ρ :=
  ⟨dot c, fin_dot ρ c, fun x _ => (val_dot c x).symm⟩

omit [DecidableEq ι] in
/-- A sum of two functions that are given by series of powers is given by a series of powers. -/
theorem near_add [CompleteSpace F] {f g : (ι → ℝ) → F} (hf : Near f q₀ ρ) (hg : Near g q₀ ρ) : Near (fun q => f q + g q) q₀ ρ := by
  obtain ⟨cf, sf, vf⟩ := hf
  obtain ⟨cg, sg, vg⟩ := hg
  refine ⟨cf + cg, fin_add sf sg, fun x hx => ?_⟩
  dsimp only
  rw [val_add ((norm_nonneg x).trans hx.le) sf sg (abs_le_of_norm hx), vf x hx, vg x hx]

omit [DecidableEq ι] in
/-- A real multiple of a function that is given by a series of powers is given by a series of powers. -/
theorem near_smul (c : ℝ) {f : (ι → ℝ) → F} (hf : Near f q₀ ρ) : Near (fun q => c • f q) q₀ ρ := by
  obtain ⟨cf, sf, vf⟩ := hf
  exact ⟨c • cf, fin_smul c sf, fun x hx => by dsimp only; rw [val_smul, vf x hx]⟩

omit [DecidableEq ι] in
/-- A difference of two functions that are given by series of powers is given by a series of powers. -/
theorem near_sub [CompleteSpace F] {f g : (ι → ℝ) → F} (hf : Near f q₀ ρ) (hg : Near g q₀ ρ) : Near (fun q => f q - g q) q₀ ρ := by
  have := near_add hf (near_smul (-1) hg)
  simpa [sub_eq_add_neg] using this

/-- A finite sum of functions that are given by series of powers is given by a series of powers. -/
theorem near_sum [CompleteSpace F] {κ : Type*} (t : Finset κ) {f : κ → (ι → ℝ) → F} (hf : ∀ c ∈ t, Near (f c) q₀ ρ) : Near (fun q => ∑ c ∈ t, f c q) q₀ ρ := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using near_const (0 : F) q₀ ρ
  | insert c t hc ih =>
    have := near_add (hf c (Finset.mem_insert_self c t)) (ih fun c' hc' => hf c' (Finset.mem_insert_of_mem hc'))
    simpa [Finset.sum_insert hc] using this
end

/-- A variable is given by a series of powers. -/
theorem near_coord (j : ι) (q₀ : ι → ℝ) (ρ : ℝ) : Near (fun q : ι → ℝ => q j) q₀ ρ := by
  refine ⟨dot (q₀ j) + one (Finsupp.single j 1) 1, fin_add (fin_dot ρ _) (fin_one ρ _ _), fun x hx => ?_⟩
  dsimp only
  rw [val_add ((norm_nonneg x).trans hx.le) (fin_dot ρ _) (fin_one ρ _ _) (abs_le_of_norm hx), val_dot, val_one, mon_line, pow_one, smul_eq_mul, mul_one, Pi.add_apply]

/-- A product of two real functions that are given by series of powers is given by a series of powers. -/
theorem near_mul {q₀ : ι → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : (ι → ℝ) → ℝ} (hf : Near f q₀ ρ) (hg : Near g q₀ ρ) : Near (fun q => f q * g q) q₀ ρ := by
  obtain ⟨cf, sf, vf⟩ := hf
  obtain ⟨cg, sg, vg⟩ := hg
  refine ⟨conv (ten cf 1) cg, fin_conv hρ (fin_ten sf 1) sg, fun x hx => ?_⟩
  dsimp only
  rw [val_conv hρ (fin_ten sf 1) sg (abs_le_of_norm hx), val_ten hρ sf 1 (abs_le_of_norm hx), vf x hx, vg x hx]
  simp

/-- The exponential of a real multiple of a variable is given by a series of powers, at every radius. -/
theorem near_exp (j : ι) (c : ℝ) (q₀ : ι → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : Near (fun q : ι → ℝ => Real.exp (c * q j)) q₀ ρ :=
  ⟨expo j c (Real.exp (c * q₀ j)), fin_expo hρ j c _, fun x _ => by dsimp only; rw [val_expo, ← Real.exp_add, Pi.add_apply, mul_add]⟩

#print axioms fin_cA
#print axioms fin_cB
#print axioms vA11
#print axioms vA10
#print axioms vA01
#print axioms vA00
#print axioms vB1
#print axioms vB0
#print axioms vR
#print axioms point
#print axioms cont_ball
#print axioms slope_ball
#print axioms on_plane
#print axioms fin_mono
#print axioms cA_zero
#print axioms state
#print axioms begins
#print axioms val_one
#print axioms fin_one
#print axioms begins_power
#print axioms begins_const
#print axioms not_zero
#print axioms begins_wave
#print axioms abs_le_of_norm
#print axioms near_const
#print axioms near_add
#print axioms near_smul
#print axioms near_sub
#print axioms near_sum
#print axioms near_coord
#print axioms near_mul
#print axioms near_exp
end Beginnings

#print axioms Beginnings.begins
#print axioms Beginnings.begins_power
#print axioms Beginnings.begins_const
#print axioms Beginnings.not_zero
#print axioms Beginnings.begins_wave
