import Placestates

/- **Two places that act on each other, and states that obey the equations of both.**

In `Placestates` each equation is about the variable of its own place, so the places do not act on each other. Here they do. There are two places. Each place `x` has a size `a x` and a field `f x`. The equation of the place `x` is

`K⁻² (- ∂²/∂(a x)² + ∂²/∂(f x)²) Ψ = (U x (a x) + G (f 0 - f 1)) Ψ + 2 K⁻¹ E x Ψ`.

The size counts with the negative sign, as in relativity. `U x` is any potential for the size, `E x` is the energy of the content at the place `x`, and `G` is any function of the difference of the two fields. It stands in both equations. This is how a field on a lattice stores energy in the difference between neighbours, with one thing left out: the energy does not depend on the sizes.

The two equations do not commute. If the energies `E 0` and `E 1` commute, their commutator is `- 2 K⁻² G' (f 0 - f 1) (∂/∂(f 0) + ∂/∂(f 1))`. So every joint state with three continuous slopes depends on the fields only through their difference where `G' ≠ 0`. This operator commutes with `G`, and this is why there are joint states.

**What is proved.** Let `A` solve `K⁻² A'' = (G - λ) A` and let `u x` solve `- K⁻² (u x)'' = (U x + λ + 2 K⁻¹ e x) (u x)`, for one number `λ` and the energies `e x` that a vector `w` of the content has (`E x w = e x • w`). Then `A (f 0 - f 1) * u 0 (a 0) * u 1 (a 1) • w` solves the usual equation of both places (`joint_solves`) and obeys both equations in the weak form of `Anylaw` in every compact set (`joint_obeys`). If `G` and `U x` are continuous there are such states for every `λ`, every `K ≠ 0`, every such `w` and every value and slope of `A`, `u 0` and `u 1` at one point, and they are not zero (`there_are`). The equations are smooth enough for the theorem on time if `G` and `U x` are (`law_smooth`).

**What this does not show.** The theorem on time is not applied here. Sums of such states over several `λ` and several `w` solve the equations too, because the equations are linear, but this is not proved here. The state depends on the fields only through their difference. There are only two places. With the factor of the size that relativity gives to the energy of the difference, `exp (4 a x)`, there is no joint state other than zero (`Nojoint`). With three places in a chain, each pair of neighbours joined as here, without that factor, a computation finds none either (`jointstates.py`). -/
namespace Jointstates
open scoped InnerProductSpace
open Set Function Anylaw Strongweak Movingwave

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The heavy variables: `(x, 0)` is the size of the place `x`, and `(x, 1)` is its field. -/
abbrev Var := Fin 2 × Fin 2

/-- The difference of the two fields. -/
def gap (q : Var → ℝ) : ℝ := q (0, 1) - q (1, 1)

/-- How fast the difference of the fields changes along the variable `i`. -/
def sg (i : Var) : ℝ := (if ((0 : Fin 2), (1 : Fin 2)) = i then 1 else 0) - (if ((1 : Fin 2), (1 : Fin 2)) = i then 1 else 0)

/-- How fast the size of the place `x` changes along the variable `i`. -/
def sz (x : Fin 2) (i : Var) : ℝ := if (x, (0 : Fin 2)) = i then 1 else 0

/-- The metric of the place `x`: `-1` for its size, `1` for its field, and nothing for the other place. -/
def metric (x : Fin 2) (_ : Var → ℝ) (i j : Var) : ℝ := if i = j then (if i.1 = x then (if i.2 = 0 then -1 else 1) else 0) else 0

/-- The potential of the place `x`: one of its own size, and one of the difference of the fields. -/
def pot (U : Fin 2 → ℝ → ℝ) (G : ℝ → ℝ) (x : Fin 2) (q : Var → ℝ) : ℝ := U x (q (x, 0)) + G (gap q)

/-- **The equation without time of the place `x`.** -/
noncomputable def law (U : Fin 2 → ℝ → ℝ) (G : ℝ → ℝ) (E : Fin 2 → W →L[ℂ] W) (x : Fin 2) : Law Var W :=
  weak (metric x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (pot U G x) fun _ => E x

theorem gap_along (q : Var → ℝ) (t : ℝ) (i : Var) : gap (q + t • along i) = gap q + t * sg i := by
  simp only [gap, sg, along, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  ring

theorem size_along (q : Var → ℝ) (t : ℝ) (i : Var) (x : Fin 2) : (q + t • along i) (x, 0) = q (x, 0) + t * sz x i := by
  simp only [sz, along, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

/-- The slope of a function of one variable along a line. -/
theorem line {α α' : ℝ → ℂ} (h : ∀ t, HasDerivAt α (α' t) t) (g s : ℝ) : HasDerivAt (fun t : ℝ => α (g + t * s)) ((s : ℂ) * α' g) 0 := by
  have i : HasDerivAt (fun t : ℝ => g + t * s) s 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add g
  have := (h (g + 0 * s)).scomp (0 : ℝ) i
  rw [zero_mul, add_zero] at this
  exact this.congr_deriv (Complex.real_smul ..)

/-- A function of the difference of the fields times a function of each size. -/
def trip (α β₀ β₁ : ℝ → ℂ) (q : Var → ℝ) : ℂ := α (gap q) * (β₀ (q (0, 0)) * β₁ (q (1, 0)))

/-- The slope of such a product along each variable. -/
theorem trip_slope {α α' β₀ β₀' β₁ β₁' : ℝ → ℂ} (hα : ∀ t, HasDerivAt α (α' t) t) (h₀ : ∀ t, HasDerivAt β₀ (β₀' t) t) (h₁ : ∀ t, HasDerivAt β₁ (β₁' t) t) (i : Var) :
    SlopeOn univ (along i) (trip α β₀ β₁) fun q => (sg i : ℂ) * trip α' β₀ β₁ q + (sz 0 i : ℂ) * trip α β₀' β₁ q + (sz 1 i : ℂ) * trip α β₀ β₁' q := fun q _ => by
  have e : (fun t : ℝ => trip α β₀ β₁ (q + t • along i)) = fun t : ℝ => α (gap q + t * sg i) * (β₀ (q (0, 0) + t * sz 0 i) * β₁ (q (1, 0) + t * sz 1 i)) := by
    funext t
    simp only [trip, gap_along, size_along]
  rw [e]
  refine ((line hα (gap q) (sg i)).mul ((line h₀ (q (0, 0)) (sz 0 i)).mul (line h₁ (q (1, 0)) (sz 1 i)))).congr_deriv ?_
  simp only [trip, zero_mul, add_zero, Pi.mul_apply]
  ring

/-- **The state**: a wave in the difference of the fields, a wave in each size, and a vector of the content. -/
def state (A : ℝ → ℂ) (u : Fin 2 → ℝ → ℂ) (w : W) (q : Var → ℝ) : W := trip A (u 0) (u 1) q • w

/-- Its first slopes. -/
def state₁ (A A₁ : ℝ → ℂ) (u u₁ : Fin 2 → ℝ → ℂ) (w : W) (i : Var) (q : Var → ℝ) : W :=
  ((sg i : ℂ) * trip A₁ (u 0) (u 1) q + (sz 0 i : ℂ) * trip A (u₁ 0) (u 1) q + (sz 1 i : ℂ) * trip A (u 0) (u₁ 1) q) • w

/-- The number in front of the vector in the second slopes. -/
def coef₂ (A A₁ A₂ : ℝ → ℂ) (u u₁ u₂ : Fin 2 → ℝ → ℂ) (i j : Var) (q : Var → ℝ) : ℂ :=
  (sg i : ℂ) * ((sg j : ℂ) * trip A₂ (u 0) (u 1) q + (sz 0 j : ℂ) * trip A₁ (u₁ 0) (u 1) q + (sz 1 j : ℂ) * trip A₁ (u 0) (u₁ 1) q)
    + (sz 0 i : ℂ) * ((sg j : ℂ) * trip A₁ (u₁ 0) (u 1) q + (sz 0 j : ℂ) * trip A (u₂ 0) (u 1) q + (sz 1 j : ℂ) * trip A (u₁ 0) (u₁ 1) q)
    + (sz 1 i : ℂ) * ((sg j : ℂ) * trip A₁ (u 0) (u₁ 1) q + (sz 0 j : ℂ) * trip A (u₁ 0) (u₁ 1) q + (sz 1 j : ℂ) * trip A (u 0) (u₂ 1) q)

/-- Its second slopes. -/
def state₂ (A A₁ A₂ : ℝ → ℂ) (u u₁ u₂ : Fin 2 → ℝ → ℂ) (w : W) (i j : Var) (q : Var → ℝ) : W := coef₂ A A₁ A₂ u u₁ u₂ i j q • w

/-- The metric of a place picks the second slope along its field less the one along its size. -/
theorem diag (x : Fin 2) (q : Var → ℝ) (F : Var → Var → ℂ) : ∑ i, ∑ j, (metric x q i j : ℂ) * F i j = F (x, 1) (x, 1) - F (x, 0) (x, 0) := by
  revert x
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, metric] <;> ring

/-- The second slope along the field of a place. -/
theorem coef_field (A A₁ A₂ : ℝ → ℂ) (u u₁ u₂ : Fin 2 → ℝ → ℂ) (x : Fin 2) (q : Var → ℝ) : coef₂ A A₁ A₂ u u₁ u₂ (x, 1) (x, 1) q = trip A₂ (u 0) (u 1) q := by
  revert x
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [coef₂, sg, sz]

/-- The second slope along the size of the first place. -/
theorem coef_size₀ (A A₁ A₂ : ℝ → ℂ) (u u₁ u₂ : Fin 2 → ℝ → ℂ) (q : Var → ℝ) : coef₂ A A₁ A₂ u u₁ u₂ (0, 0) (0, 0) q = trip A (u₂ 0) (u 1) q := by
  simp [coef₂, sg, sz]

/-- The second slope along the size of the second place. -/
theorem coef_size₁ (A A₁ A₂ : ℝ → ℂ) (u u₁ u₂ : Fin 2 → ℝ → ℂ) (q : Var → ℝ) : coef₂ A A₁ A₂ u u₁ u₂ (1, 0) (1, 0) q = trip A (u 0) (u₂ 1) q := by
  simp [coef₂, sg, sz]

/-- **The product solves the equations of both places.** `A` solves the equation of the difference of the fields with the number `lam`, and `u x` solves the equation of the size of the place `x` with the same number and with the energy `e x`. The vector `w` of the content has the energy `e x` at the place `x`. Then the product solves the usual equation of each place. -/
theorem joint_solves {U : Fin 2 → ℝ → ℝ} {G : ℝ → ℝ} {E : Fin 2 → W →L[ℂ] W} {K lam : ℝ} {e : Fin 2 → ℝ} {w : W} (hw : ∀ x, E x w = (e x : ℂ) • w)
    {A A₁ A₂ : ℝ → ℂ} (hA : ∀ t, HasDerivAt A (A₁ t) t) (hA₁ : ∀ t, HasDerivAt A₁ (A₂ t) t) (cA₂ : Continuous A₂) (eA : ∀ t, (K : ℂ)⁻¹ ^ 2 * A₂ t = ((G t : ℂ) - lam) * A t)
    {u u₁ u₂ : Fin 2 → ℝ → ℂ} (hu : ∀ x t, HasDerivAt (u x) (u₁ x t) t) (hu₁ : ∀ x t, HasDerivAt (u₁ x) (u₂ x t) t) (cu₂ : ∀ x, Continuous (u₂ x))
    (eu : ∀ x t, -((K : ℂ)⁻¹ ^ 2 * u₂ x t) = ((U x t : ℂ) + lam + 2 * (K : ℂ)⁻¹ * e x) * u x t) (x : Fin 2) :
    Solves univ K (metric x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (pot U G x) (fun _ => E x) (state A u w) (state₁ A A₁ u u₁ w) (state₂ A A₁ A₂ u u₁ u₂ w) := by
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have cA₁ : Continuous A₁ := continuous_iff_continuousAt.mpr fun t => (hA₁ t).continuousAt
  have cu : ∀ x, Continuous (u x) := fun x => continuous_iff_continuousAt.mpr fun t => (hu x t).continuousAt
  have cu₁ : ∀ x, Continuous (u₁ x) := fun x => continuous_iff_continuousAt.mpr fun t => (hu₁ x t).continuousAt
  have c0 := cu 0
  have c1 := cu 1
  have d0 := cu₁ 0
  have d1 := cu₁ 1
  have e0 := cu₂ 0
  have e1 := cu₂ 1
  refine ⟨?_, fun i => ?_, fun i j => ?_, fun i q hq => ?_, fun i j q hq => ?_, fun q _ => ?_⟩
  · refine Continuous.continuousOn ?_
    unfold state trip gap
    fun_prop
  · refine Continuous.continuousOn ?_
    unfold state₁ trip gap
    fun_prop
  · refine Continuous.continuousOn ?_
    unfold state₂ coef₂ trip gap
    fun_prop
  · exact (trip_slope hA (hu 0) (hu 1) i q hq).smul_const w
  · exact ((((trip_slope hA₁ (hu 0) (hu 1) j q hq).const_mul (sg i : ℂ)).add ((trip_slope hA (hu₁ 0) (hu 1) j q hq).const_mul (sz 0 i : ℂ))).add ((trip_slope hA (hu 0) (hu₁ 1) j q hq).const_mul (sz 1 i : ℂ))).smul_const w
  · have key : (K : ℂ)⁻¹ ^ 2 * (trip A₂ (u 0) (u 1) q - coef₂ A A₁ A₂ u u₁ u₂ (x, 0) (x, 0) q) = ((pot U G x q : ℝ) : ℂ) * trip A (u 0) (u 1) q + 2 * (K : ℂ)⁻¹ * ((e x : ℂ) * trip A (u 0) (u 1) q) := by
      have a := eA (gap q)
      revert x
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [coef_size₀]
        have b := eu 0 (q (0, 0))
        simp only [trip, pot, Complex.ofReal_add]
        linear_combination (u 0 (q (0, 0)) * u 1 (q (1, 0))) * a + (A (gap q) * u 1 (q (1, 0))) * b
      · rw [coef_size₁]
        have b := eu 1 (q (1, 0))
        simp only [trip, pot, Complex.ofReal_add]
        linear_combination (u 0 (q (0, 0)) * u 1 (q (1, 0))) * a + (A (gap q) * u 0 (q (0, 0))) * b
    have sum : ∑ i, ∑ j, (metric x q i j : ℂ) • state₂ A A₁ A₂ u u₁ u₂ w i j q = (trip A₂ (u 0) (u 1) q - coef₂ A A₁ A₂ u u₁ u₂ (x, 0) (x, 0) q) • w := by
      simp only [state₂, smul_smul, ← Finset.sum_smul]
      rw [diag, coef_field]
    rw [sum]
    simp only [state, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, mul_zero, add_zero, map_smul, hw, smul_smul, ← add_smul]
    refine congrArg (· • w) ?_
    linear_combination key

/-- The coefficients of both equations are as smooth as the theorem on time asks, if the potentials are. -/
theorem law_fine {U : Fin 2 → ℝ → ℝ} {G : ℝ → ℝ} (E : Fin 2 → W →L[ℂ] W) {n : ℕ} (sU : ∀ x, ContDiff ℝ (n + 3 : ℕ) (U x)) (sG : ContDiff ℝ (n + 3 : ℕ) G) (x : Fin 2) :
    Fine univ n (metric x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (pot U G x) fun _ => E x := by
  refine ⟨fun i j => contDiffOn_const, fun _ _ i j => ?_, fun i => contDiffOn_const, fun i => contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_, contDiffOn_const⟩
  · unfold metric
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  · unfold pot gap
    exact (((sU x).comp (contDiff_apply ℝ ℝ (x, (0 : Fin 2)))).add (sG.comp ((contDiff_apply ℝ ℝ ((0 : Fin 2), (1 : Fin 2))).sub (contDiff_apply ℝ ℝ ((1 : Fin 2), (1 : Fin 2)))))).contDiffOn

/-- **The equations of both places are smooth enough for the theorem on time.** -/
theorem law_smooth {U : Fin 2 → ℝ → ℝ} {G : ℝ → ℝ} (E : Fin 2 → W →L[ℂ] W) {n : ℕ} (sU : ∀ x, ContDiff ℝ (n + 3 : ℕ) (U x)) (sG : ContDiff ℝ (n + 3 : ℕ) G) (x : Fin 2) : SmoothOn univ (law U G E x) n :=
  weak_smooth isOpen_univ (law_fine E sU sG x)

/-- **The product obeys the equations without time of both places**, in the weak form of `Anylaw`, in every compact set of the heavy variables. -/
theorem joint_obeys [CompleteSpace W] {U : Fin 2 → ℝ → ℝ} {G : ℝ → ℝ} (cU : ∀ x, Continuous (U x)) (cG : Continuous G) {E : Fin 2 → W →L[ℂ] W} {K lam : ℝ} {e : Fin 2 → ℝ} {w : W} (hw : ∀ x, E x w = (e x : ℂ) • w)
    {A A₁ A₂ : ℝ → ℂ} (hA : ∀ t, HasDerivAt A (A₁ t) t) (hA₁ : ∀ t, HasDerivAt A₁ (A₂ t) t) (cA₂ : Continuous A₂) (eA : ∀ t, (K : ℂ)⁻¹ ^ 2 * A₂ t = ((G t : ℂ) - lam) * A t)
    {u u₁ u₂ : Fin 2 → ℝ → ℂ} (hu : ∀ x t, HasDerivAt (u x) (u₁ x t) t) (hu₁ : ∀ x t, HasDerivAt (u₁ x) (u₂ x t) t) (cu₂ : ∀ x, Continuous (u₂ x))
    (eu : ∀ x t, -((K : ℂ)⁻¹ ^ 2 * u₂ x t) = ((U x t : ℂ) + lam + 2 * (K : ℂ)⁻¹ * e x) * u x t) {k : Set (Var → ℝ)} (kc : IsCompact k) (x : Fin 2) : Obeys (law U G E x) K k (state A u w) := by
  have fit : Fit univ (metric x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (pot U G x) fun _ => E x := by
    refine ⟨fun i j => contDiffOn_const, fun _ _ i j => ?_, fun i => contDiffOn_const, fun i => contDiffOn_const, continuousOn_const, continuousOn_const, ?_, continuousOn_const⟩
    · unfold metric
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
    · unfold pot gap
      exact (((cU x).comp (continuous_apply (x, (0 : Fin 2)))).add (cG.comp ((continuous_apply ((0 : Fin 2), (1 : Fin 2))).sub (continuous_apply ((1 : Fin 2), (1 : Fin 2)))))).continuousOn
  exact strong_weak isOpen_univ kc (subset_univ k) fit (joint_solves hw hA hA₁ cA₂ eA hu hu₁ cu₂ eu x)

/-- **There are states other than zero that obey the equations of both places.** The potentials `U x` of the sizes and the potential `G` of the difference of the fields are any continuous functions. Take any `K ≠ 0`, any number `lam`, any vector `w ≠ 0` of the content with the energies `e x`, any point `q₀` of the heavy variables, and any values `y`, `yu x ≠ 0` and slopes `z`, `zu x` there. Then there are a wave `A` in the difference of the fields and waves `u x` in the sizes with these values and slopes, and their product with `w` obeys the equations of both places in every compact set, is continuous, and is not zero at `q₀`. -/
theorem there_are [CompleteSpace W] {U : Fin 2 → ℝ → ℝ} {G : ℝ → ℝ} (cU : ∀ x, Continuous (U x)) (cG : Continuous G) {E : Fin 2 → W →L[ℂ] W} {K : ℝ} (K0 : K ≠ 0) (lam : ℝ) {e : Fin 2 → ℝ} {w : W} (hw : ∀ x, E x w = (e x : ℂ) • w) (w0 : w ≠ 0)
    (q₀ : Var → ℝ) {y : ℂ} (y0 : y ≠ 0) (z : ℂ) {yu : Fin 2 → ℂ} (yu0 : ∀ x, yu x ≠ 0) (zu : Fin 2 → ℂ) :
    ∃ (A A₁ : ℝ → ℂ) (u u₁ : Fin 2 → ℝ → ℂ), A (gap q₀) = y ∧ A₁ (gap q₀) = z ∧ (∀ t, HasDerivAt A (A₁ t) t) ∧ (∀ x, u x (q₀ (x, 0)) = yu x ∧ u₁ x (q₀ (x, 0)) = zu x ∧ ∀ t, HasDerivAt (u x) (u₁ x t) t)
      ∧ Continuous (state A u w) ∧ state A u w q₀ ≠ 0 ∧ ∀ k, IsCompact k → ∀ x, Obeys (law U G E x) K k (state A u w) := by
  obtain ⟨A, A₁, A₂, sA, Ay, Az⟩ := Placestates.one_line (S := Unit) (c := ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun t => G t - lam, fun _ _ => 0⟩) (a := ()) continuous_const continuous_const continuous_const continuous_const continuous_const
    (cG.sub continuous_const) continuous_const (fun _ => one_ne_zero) K0 (gap q₀) y z
  choose u u₁ u₂ su uy uz using fun x : Fin 2 => Placestates.one_line (S := Unit) (c := ⟨fun _ => -1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun t => U x t + lam, fun _ _ => e x⟩) (a := ()) continuous_const continuous_const continuous_const continuous_const continuous_const
    ((cU x).add continuous_const) continuous_const (fun _ => by norm_num) K0 (q₀ (x, 0)) (yu x) (zu x)
  have hA : ∀ t, HasDerivAt A (A₁ t) t := fun t => sA.slope t trivial
  have hA₁ : ∀ t, HasDerivAt A₁ (A₂ t) t := fun t => sA.slope₁ t trivial
  have eA : ∀ t, (K : ℂ)⁻¹ ^ 2 * A₂ t = ((G t : ℂ) - lam) * A t := fun t => by
    have := sA.equation t trivial
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_sub] at this
    linear_combination this
  have hu : ∀ x t, HasDerivAt (u x) (u₁ x t) t := fun x t => (su x).slope t trivial
  have hu₁ : ∀ x t, HasDerivAt (u₁ x) (u₂ x t) t := fun x t => (su x).slope₁ t trivial
  have eu : ∀ x t, -((K : ℂ)⁻¹ ^ 2 * u₂ x t) = ((U x t : ℂ) + lam + 2 * (K : ℂ)⁻¹ * e x) * u x t := fun x t => by
    have := (su x).equation t trivial
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_neg] at this
    linear_combination this
  have cA₂ : Continuous A₂ := continuousOn_univ.mp sA.cont₂
  have cu₂ : ∀ x, Continuous (u₂ x) := fun x => continuousOn_univ.mp (su x).cont₂
  refine ⟨A, A₁, u, u₁, Ay, Az, hA, fun x => ⟨uy x, uz x, hu x⟩, continuousOn_univ.mp (joint_solves hw hA hA₁ cA₂ eA hu hu₁ cu₂ eu 0).cont, ?_, fun k kc x => joint_obeys cU cG hw hA hA₁ cA₂ eA hu hu₁ cu₂ eu kc x⟩
  rw [state, trip, Ay, uy, uy]
  exact smul_ne_zero (mul_ne_zero y0 (mul_ne_zero (yu0 0) (yu0 1))) w0

#print axioms gap_along
#print axioms size_along
#print axioms line
#print axioms trip_slope
#print axioms diag
#print axioms coef_field
#print axioms coef_size₀
#print axioms coef_size₁
#print axioms joint_solves
#print axioms law_fine
#print axioms law_smooth
#print axioms joint_obeys
#print axioms there_are
end Jointstates
