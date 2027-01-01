import Manystarts
import Anygoes

/- **Packets for a whole family of histories.**

`Anygoes.goes_exist` gives a packet along one history. To speak about all histories that start in a bounded region, the packets have to depend continuously on the start and on the moment together, and no packet may be wider than a fixed number. This is what `Manystarts.Flows` asks.

**What is proved.** Along every family of histories that is continuous in the start and the moment together there is such a family of packets (`flows_exist`). The starts are in a closed and bounded set, and the width of the packet at the start may depend on the start. The linear equation of the widths is solved once, in the algebra of the continuous functions of the start with values in the matrices.

The family of histories is not an assumption. Near every history there are histories for all starts in a ball, for the same time `T`, and they stay as close to the given one as one likes (`near_starts`). A history is fixed by its start (`motion_one`). If a history goes on for the time `T` from each start in a set, these histories are continuous in the start and the moment together (`starts_cont`). So there is a family of histories with packets for every closed and bounded set of such starts (`flows_starts`), and for a ball around the start of every history (`flows_near`).

**What this does not show.** It is not shown that there is a history for a given start and a given time `T`. A history can end earlier, and then its start does not belong to the family. No value is given for the radius `δ` of the ball or for the fixed number that bounds the widths. The law is smooth everywhere, as in `Anytime`. The number of heavy variables is finite. -/
namespace Familypackets
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Historywave Anylaw Anywave Anypart Anyhistory Anyevolution Manystarts

/-! ### Part A. Families of functions of the time -/

section Tools
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

omit [CompactSpace X] in
/-- A family that is continuous in the start and the moment together is a continuous path in the space of the continuous functions of the start. -/
theorem gather {E : Type*} [NormedAddCommGroup E] {f : X × ℝ → E} (cf : Continuous f) : ∃ F : ℝ → C(X, E), Continuous F ∧ ∀ s x, F s x = f (x, s) :=
  ⟨fun s => (ContinuousMap.curry ⟨fun z : ℝ × X => f (z.2, z.1), cf.comp continuous_swap⟩) s, ContinuousMap.continuous _, fun _ _ => rfl⟩

/-- A continuous path in the space of the continuous functions of the start is continuous in the start and the moment together. -/
theorem spread {E : Type*} [NormedAddCommGroup E] {F : ℝ → C(X, E)} (cF : Continuous F) : Continuous fun z : X × ℝ => F z.2 z.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, s⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have a : Continuous fun z : X × ℝ => dist (F z.2) (F s) + dist (F s z.1) (F s x) := ((cF.comp continuous_snd).dist continuous_const).add (((F s).continuous.comp continuous_fst).dist continuous_const)
  have b := a.tendsto (x, s)
  simp only [dist_self, add_zero] at b
  exact squeeze_zero (fun _ => dist_nonneg) (fun z => (dist_triangle _ (F s z.1) _).trans (add_le_add (ContinuousMap.dist_apply_le_dist z.1) le_rfl)) b

/-- The slope of a path of functions gives the slope at each start. -/
theorem slope_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → C(X, E)} {F' : C(X, E)} {s : ℝ} (h : HasDerivAt F F' s) (x : X) : HasDerivAt (fun s => F s x) (F' x) s := by
  have := (ContinuousMap.evalCLM ℝ x : C(X, E) →L[ℝ] E).hasFDerivAt.comp_hasDerivAt s h
  exact this

/-- The integral from the start is continuous in the start and the moment together. -/
theorem sums {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : X × ℝ → E} (cf : Continuous f) :
    ∃ F : X × ℝ → E, Continuous F ∧ (∀ x, F (x, 0) = 0) ∧ ∀ x s, HasDerivAt (fun s => F (x, s)) (f (x, s)) s := by
  obtain ⟨g, cg, hg⟩ := gather cf
  have d : ∀ s, HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, g u) (g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 s) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have c : Continuous fun s => ∫ u in (0 : ℝ)..s, g u := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  refine ⟨fun z => (∫ u in (0 : ℝ)..z.2, g u) z.1, spread c, fun x => by simp, fun x s => ?_⟩
  rw [← hg]
  exact slope_at (d s) x

/-- The number in the packet, for all starts at once. -/
theorem factors {f : X × ℝ → ℂ} (cf : Continuous f) : ∃ c : X × ℝ → ℂ, Continuous c ∧ (∀ x, c (x, 0) = 1) ∧ (∀ z, c z ≠ 0) ∧ ∀ x s, HasDerivAt (fun s => c (x, s)) (f (x, s) * c (x, s)) s := by
  obtain ⟨F, cF, F0, dF⟩ := sums cf
  refine ⟨fun z => Complex.exp (F z), Complex.continuous_exp.comp cF, fun x => by simp only [F0, Complex.exp_zero], fun z => Complex.exp_ne_zero _, fun x s => ?_⟩
  exact (dF x s).cexp.congr_deriv (mul_comm _ _)

end Tools

/-! ### Part B. The widths of all packets at once -/

section Widths
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]
open Matrix Anywidths
open scoped Matrix.Norms.Operator

omit [CompactSpace X] [Fintype ι] [DecidableEq ι] in
theorem lift_cont {N : X × ℝ → ι → ι → ℝ} (cN : ∀ i j, Continuous fun z => N z i j) : Continuous fun z => lift (N z) :=
  continuous_matrix fun i j => Complex.continuous_ofReal.comp (cN i j)

/-- The two linear equations of the widths, for all starts at once. -/
theorem linears {P U S : X × ℝ → ι → ι → ℝ} (cP : ∀ i j, Continuous fun z => P z i j) (cU : ∀ i j, Continuous fun z => U z i j) (cS : ∀ i j, Continuous fun z => S z i j)
    {M₀ : X → Matrix ι ι ℂ} (c₀ : Continuous M₀) :
    ∃ A B : X × ℝ → Matrix ι ι ℂ, Continuous A ∧ Continuous B ∧ (∀ x, A (x, 0) = 1) ∧ (∀ x, B (x, 0) = M₀ x) ∧
      (∀ x s, HasDerivAt (fun s => A (x, s)) (lift (U (x, s)) * A (x, s) + lift (P (x, s)) * B (x, s)) s) ∧
      ∀ x s, HasDerivAt (fun s => B (x, s)) (-(lift (S (x, s)) * A (x, s)) - (lift (U (x, s)))ᵀ * B (x, s)) s := by
  obtain ⟨P', cP', hP⟩ := gather (lift_cont cP)
  obtain ⟨U', cU', hU⟩ := gather (lift_cont cU)
  obtain ⟨V', cV', hV⟩ := gather (lift_cont (N := fun z i j => U z j i) fun i j => cU j i)
  obtain ⟨S', cS', hS⟩ := gather (lift_cont cS)
  obtain ⟨a, b, a0, b0, ha, hb⟩ := pair cP' cU' cV' cS' (1 : C(X, Matrix ι ι ℂ)) ⟨M₀, c₀⟩
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun s => (hb s).continuousAt
  refine ⟨fun z => a z.2 z.1, fun z => b z.2 z.1, spread ca, spread cb, fun x => by simp only [a0]; rfl, fun x => by simp only [b0]; rfl, fun x s => ?_, fun x s => ?_⟩
  · refine (slope_at (ha s) x).congr_deriv ?_
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, hP, hU]
  · refine (slope_at (hb s) x).congr_deriv ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.mul_apply, hS, hV]
    rfl

/-- The two quantities that do not change, for any solution of the two linear equations. -/
theorem linear_kept {P U S : ℝ → ι → ι → ℝ} (evenP : ∀ s i j, P s i j = P s j i) (evenS : ∀ s i j, S s i j = S s j i) {M₀ : Matrix ι ι ℂ} (even₀ : M₀ᵀ = M₀)
    {A B : ℝ → Matrix ι ι ℂ} (A0 : A 0 = 1) (B0 : B 0 = M₀) (hA : ∀ s, HasDerivAt A (lift (U s) * A s + lift (P s) * B s) s) (hB : ∀ s, HasDerivAt B (-(lift (S s) * A s) - (lift (U s))ᵀ * B s) s) (s : ℝ) :
    (A s)ᴴ * B s - (B s)ᴴ * A s = M₀ - M₀ᴴ ∧ (A s)ᵀ * B s = (B s)ᵀ * A s := by
  let star' : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := { toFun := conjTranspose, map_add' := conjTranspose_add, map_smul' := fun r X => by ext; simp }
  let turn : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := { toFun := transpose, map_add' := transpose_add, map_smul' := fun r X => transpose_smul r X }
  constructor
  · have := kept (LinearMap.toContinuousLinearMap star') (fun x y => conjTranspose_mul x y)
      (fun s => show (lift (P s))ᴴ = _ by ext i j; simp [lift, evenP s j i])
      (fun s => show (lift (S s))ᴴ = _ by ext i j; simp [lift, evenS s j i])
      (fun s => show (lift (U s))ᴴ = (lift (U s))ᵀ by ext i j; simp [lift])
      (fun s => show (lift (U s))ᵀᴴ = _ by ext i j; simp [lift]) hA hB s
    rw [A0, B0] at this
    refine this.trans ?_
    show (1 : Matrix ι ι ℂ)ᴴ * M₀ - M₀ᴴ * 1 = _
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · have := kept (LinearMap.toContinuousLinearMap turn) (fun x y => transpose_mul x y)
      (fun s => show (lift (P s))ᵀ = _ by ext i j; simp [lift, evenP s j i])
      (fun s => show (lift (S s))ᵀ = _ by ext i j; simp [lift, evenS s j i])
      (fun s => rfl) (fun s => rfl) hA hB s
    rw [A0, B0] at this
    refine sub_eq_zero.mp (this.trans ?_)
    show (1 : Matrix ι ι ℂ)ᵀ * M₀ - M₀ᵀ * 1 = _
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, even₀, sub_self]

/-- **The widths of all packets at once.** They are continuous in the start and the moment together, symmetric, and have a positive imaginary part. -/
theorem shapes {P U S : X × ℝ → ι → ι → ℝ} (cP : ∀ i j, Continuous fun z => P z i j) (cU : ∀ i j, Continuous fun z => U z i j) (cS : ∀ i j, Continuous fun z => S z i j)
    (evenP : ∀ z i j, P z i j = P z j i) (evenS : ∀ z i j, S z i j = S z j i)
    {M₀ : X → ι → ι → ℂ} (c₀ : Continuous M₀) (even₀ : ∀ x i j, M₀ x i j = M₀ x j i) (wide : ∀ x, ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (M₀ x i j).im * v j) :
    ∃ M : X × ℝ → ι → ι → ℂ, Continuous M ∧ (∀ x, M (x, 0) = M₀ x) ∧ (∀ z i j, M z i j = M z j i) ∧
      (∀ x s i j, HasDerivAt (fun s => M (x, s) i j) (-(S (x, s) i j : ℂ) - ∑ k, (U (x, s) k i : ℂ) * M (x, s) k j - ∑ k, M (x, s) i k * U (x, s) k j - ∑ k, ∑ l, M (x, s) i k * P (x, s) k l * M (x, s) l j) s) ∧
      ∀ z, ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (M z i j).im * v j := by
  obtain ⟨A, B, cA, cB, A0, B0, hA, hB⟩ := linears cP cU cS (M₀ := fun x => Matrix.of (M₀ x)) c₀
  have k := fun x => linear_kept (P := fun s => P (x, s)) (U := fun s => U (x, s)) (S := fun s => S (x, s)) (fun s => evenP (x, s)) (fun s => evenS (x, s)) (M₀ := Matrix.of (M₀ x)) (by ext i j; exact even₀ x j i) (A := fun s => A (x, s)) (B := fun s => B (x, s)) (A0 x) (B0 x) (hA x) (hB x)
  have unit : ∀ z, IsUnit (A z) := fun z => Widths.invertible (M := Matrix.of (M₀ z.1)) (even₀ z.1) (wide z.1) (k z.1 z.2).1
  have sym : ∀ z i j, (B z * (A z)⁻¹) i j = (B z * (A z)⁻¹) j i := fun z i j => congrFun (congrFun (Widths.symmetric (unit z) (k z.1 z.2).2) j) i
  have cont : Continuous fun z => B z * (A z)⁻¹ := by
    refine cB.mul (continuous_iff_continuousAt.mpr fun z => ?_)
    obtain ⟨u, hu⟩ := unit z
    have i : ContinuousAt (Ring.inverse : Matrix ι ι ℂ → _) (A z) := by rw [← hu]; exact NormedRing.inverse_continuousAt u
    simp only [nonsing_inv_eq_ringInverse]
    exact ContinuousAt.comp (f := A) i cA.continuousAt
  refine ⟨fun z => B z * (A z)⁻¹, cont, fun x => ?_, sym, fun x s i j => ?_, fun z v v0 => Widths.above (M := Matrix.of (M₀ z.1)) (even₀ z.1) (wide z.1) (k z.1 z.2).1 (sym z) v0⟩
  · show B (x, 0) * (A (x, 0))⁻¹ = M₀ x
    rw [A0, B0, inv_one, Matrix.mul_one]; rfl
  · have q := quotient (V := fun s => (lift (U (x, s)))ᵀ) (fun s => unit (x, s)) (hA x) (hB x) s
    simp only [← nonsing_inv_eq_ringInverse] at q
    exact (Widths.entry q i j).congr_deriv (entries (P (x, s)) (U (x, s)) (S (x, s)) _ i j)

end Widths

section Floor
variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]

/-- A positive form that changes continuously over a closed and bounded set is above a fixed positive number. -/
theorem floors {k : Set X} (hk : IsCompact k) {N : X → ι → ι → ℝ} (cN : ∀ i j, ContinuousOn (fun z => N z i j) k) (pos : ∀ z ∈ k, ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * N z i j * x j) :
    ∃ m, 0 < m ∧ ∀ z ∈ k, ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * N z i j * x j := by
  let q : X × (ι → ℝ) → ℝ := fun p => ∑ i, ∑ j, p.2 i * N p.1 i j * p.2 j
  have compact : IsCompact (k ×ˢ Metric.sphere (0 : ι → ℝ) 1) := hk.prod (isCompact_sphere _ _)
  have cq : ContinuousOn q (k ×ˢ Metric.sphere (0 : ι → ℝ) 1) := continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    (((continuous_apply i).comp continuous_snd).continuousOn.mul ((cN i j).comp continuousOn_fst fun _ h => h.1)).mul ((continuous_apply j).comp continuous_snd).continuousOn
  have low : ∃ m, 0 < m ∧ ∀ s ∈ k, ∀ y : ι → ℝ, ‖y‖ = 1 → m ≤ q (s, y) := by
    rcases (k ×ˢ Metric.sphere (0 : ι → ℝ) 1).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun s hs y hy => ?_⟩
      have : (s, y) ∈ k ×ˢ Metric.sphere (0 : ι → ℝ) 1 := ⟨hs, by simpa using hy⟩
      rw [h] at this; exact this.elim
    · obtain ⟨p, hp, least⟩ := compact.exists_isMinOn h cq
      have n1 : ‖p.2‖ = 1 := by simpa using hp.2
      refine ⟨q p, pos p.1 hp.1 p.2 fun z => ?_, fun s hs y hy => least (show (s, y) ∈ _ from ⟨hs, by simpa using hy⟩)⟩
      rw [z, norm_zero] at n1; exact zero_ne_one n1
  obtain ⟨m, m0, hm⟩ := low
  refine ⟨m / (Fintype.card ι + 1), by positivity, fun s hs x => ?_⟩
  by_cases x0 : x = 0
  · simp [x0]
  have n0 : 0 < ‖x‖ := norm_pos_iff.mpr x0
  have one := hm s hs (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
  have scale : q (s, ‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * ∑ i, ∑ j, x i * N s i j * x j := by
    simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [scale, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at one
  have sq : ∑ i, x i ^ 2 ≤ (Fintype.card ι + 1) * ‖x‖ ^ 2 := by
    have : ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [sq_nonneg ‖x‖]
  refine le_trans ?_ one
  calc m / (Fintype.card ι + 1) * ∑ i, x i ^ 2 ≤ m / (Fintype.card ι + 1) * ((Fintype.card ι + 1) * ‖x‖ ^ 2) := by gcongr
    _ = m * ‖x‖ ^ 2 := by field_simp

end Floor

/-! ### Part C. The packets along a family of histories -/

section Packets
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The slopes of the coefficients change continuously along a family of paths. -/
theorem slopes_along {X : Type*} [TopologicalSpace X] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : X → ι → ℝ} (cQ : Continuous Q) (cP : Continuous P) :
    (Continuous fun z => ham L (P z) (Q z)) ∧ (∀ i, Continuous fun z => speed L (P z) (Q z) i) ∧ (∀ i j, Continuous fun z => shear L (P z) (Q z) i j) ∧ ∀ i j, Continuous fun z => bowl (ham L (P z)) (Q z) i j := by
  obtain ⟨s₁, s₂, -, s₄, s₅⟩ := slopes_cont o
  have pull : ∀ {f : (ι → ℝ) × (ι → ℝ) → ℝ}, Continuous f → Continuous fun z => f (Q z, P z) := fun cf => cf.comp (cQ.prodMk cP)
  refine ⟨?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · have h := pull s₁
    exact h
  · have h := pull (s₂ i)
    exact h
  · have h := pull (s₄ i j)
    exact h
  · have h := pull (s₅ i j)
    exact h

omit [DecidableEq ι] in
/-- The rate of the number in the packet changes continuously along a family of paths. -/
theorem rate_along {X : Type*} [TopologicalSpace X] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : X → ι → ℝ} (cQ : Continuous Q) (cP : Continuous P) {M : X → ι → ι → ℂ} (cM : Continuous M) :
    Continuous fun z => -(1 / 2) * (starRingEnd ℂ) (trace L (Q z) (fun i => (P z i : ℂ)) fun i j => (starRingEnd ℂ) (M z i j)) := by
  have cMe : ∀ i j, Continuous fun z => M z i j := fun i j => (continuous_apply j).comp ((continuous_apply i).comp cM)
  have a : Continuous fun z => ∑ i, ∑ j, (L.metric (Q z) i j : ℂ) * (starRingEnd ℂ) (M z i j) := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp ((o.metric i j).continuous.comp cQ)).mul (Complex.continuous_conj.comp (cMe i j))
  have b : Continuous fun z => ∑ i, (L.first (Q z) i : ℂ) * (P z i : ℂ) := continuous_finset_sum _ fun i _ => (Complex.continuous_ofReal.comp ((o.first i).continuous.comp cQ)).mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp cP))
  have d : Continuous fun z => 2 * (L.fade (Q z) : ℂ) := continuous_const.mul (Complex.continuous_ofReal.comp (o.fade.continuous.comp cQ))
  exact continuous_const.mul (Complex.continuous_conj.comp ((a.add b).add d))

/-- The widths along a family of continuous paths, if the starts are a compact space. -/
theorem widths_along {X : Type*} [TopologicalSpace X] [CompactSpace X] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : X × ℝ → ι → ℝ} (cQ : Continuous Q) (cP : Continuous P)
    {M₀ : X → ι → ι → ℂ} (c₀ : Continuous M₀) (even₀ : ∀ x i j, M₀ x i j = M₀ x j i) (wide : ∀ x, ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (M₀ x i j).im * v j) :
    ∃ M : X × ℝ → ι → ι → ℂ, Continuous M ∧ (∀ x, M (x, 0) = M₀ x) ∧ (∀ z i j, M z i j = M z j i) ∧
      (∀ x s i j, HasDerivAt (fun s => M (x, s) i j) (widens L (P (x, s)) (Q (x, s)) (M (x, s)) i j) s) ∧ ∀ z, ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (M z i j).im * v j := by
  obtain ⟨-, -, s₄, s₅⟩ := slopes_along o cQ cP
  exact shapes (P := fun z => L.metric (Q z)) (U := fun z => shear L (P z) (Q z)) (S := fun z => bowl (ham L (P z)) (Q z)) (fun i j => (o.metric i j).continuous.comp cQ)
    s₄ s₅ (fun z i j => o.even (Q z) i j) (fun z i j => bowl_even _ (Q z) i j) c₀ even₀ wide

/-- The number and the phase along a family of continuous paths, if the starts are a compact space. -/
theorem rest_along {X : Type*} [TopologicalSpace X] [CompactSpace X] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : X × ℝ → ι → ℝ} (cQ : Continuous Q) (cP : Continuous P) {M : X × ℝ → ι → ι → ℂ} (cM : Continuous M) :
    ∃ (c : X × ℝ → ℂ) (A : X × ℝ → ℝ), Continuous c ∧ Continuous A ∧ (∀ x, c (x, 0) = 1) ∧ (∀ x, A (x, 0) = 0) ∧ (∀ z, c z ≠ 0) ∧
      (∀ x s, HasDerivAt (fun s => c (x, s)) (-(1 / 2) * (starRingEnd ℂ) (trace L (Q (x, s)) (fun i => (P (x, s) i : ℂ)) fun i j => (starRingEnd ℂ) (M (x, s) i j)) * c (x, s)) s) ∧
      ∀ x s, HasDerivAt (fun s => A (x, s)) (∑ i, P (x, s) i * speed L (P (x, s)) (Q (x, s)) i - 1 / 2 * ham L (P (x, s)) (Q (x, s))) s := by
  obtain ⟨s₁, s₂, -⟩ := slopes_along o cQ cP
  have phase : Continuous fun z => ∑ i, P z i * speed L (P z) (Q z) i - 1 / 2 * ham L (P z) (Q z) :=
    (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp cP).mul (s₂ i)).sub (continuous_const.mul s₁)
  obtain ⟨c, cc, c0, cn, dc⟩ := factors (rate_along o cQ cP cM)
  obtain ⟨A, cA, A0, dA⟩ := sums phase
  exact ⟨c, A, cc, cA, c0, A0, cn, dc, dA⟩

open Classical in
/-- A family over the points of `Z`, continued by zero to all starts. -/
noncomputable def fill {P E : Type*} [Zero E] (Z : Set P) (f : Z × ℝ → E) (z : P) (s : ℝ) : E := if h : z ∈ Z then f (⟨z, h⟩, s) else 0

theorem fill_is {P E : Type*} [Zero E] {Z : Set P} (f : Z × ℝ → E) {z : P} (h : z ∈ Z) : fill Z f z = fun s => f (⟨z, h⟩, s) := by
  funext s
  rw [fill, dif_pos h]

theorem fill_cont {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] [Zero E] {Z : Set P} {f : Z × ℝ → E} (cf : Continuous f) (S : Set ℝ) : ContinuousOn (fun y : P × ℝ => fill Z f y.1 y.2) (Z ×ˢ S) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (Z ×ˢ S).restrict (fun y : P × ℝ => fill Z f y.1 y.2) = fun y : ↥(Z ×ˢ S) => f (⟨y.1.1, y.2.1⟩, y.1.2) := funext fun y => congrFun (fill_is f y.2.1) y.1.2
  rw [this]
  exact cf.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val))

/-- A family of paths on `[0, T]`, continued to all moments. -/
theorem longer {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] {Z : Set P} {T : ℝ} (T0 : 0 ≤ T) {f : P → ℝ → E} (cf : ContinuousOn (fun y : P × ℝ => f y.1 y.2) (Z ×ˢ Icc 0 T)) :
    ∃ F : Z × ℝ → E, Continuous F ∧ ∀ z : Z, ∀ s ∈ Icc 0 T, F (z, s) = f z s :=
  have c : Continuous fun y : Z × ℝ => ((y.1 : P), (projIcc 0 T T0 y.2 : ℝ)) := (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  ⟨fun y => f y.1 (projIcc 0 T T0 y.2), cf.comp_continuous c fun y => ⟨y.1.2, (projIcc 0 T T0 y.2).2⟩,
    fun z s hs => by simp only [projIcc_of_mem T0 hs]⟩

/-- **Along every family of histories there is a family of packets.** The starts are in a closed and bounded set `Z`, and the histories are continuous in the start and the moment together. The width `M₀` at the start may depend on the start. It is symmetric, has a positive imaginary part, and is continuous on `Z`. The phase `A` is continuous too, and the number `c` is never zero. -/
theorem flows_exist {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (T0 : 0 ≤ T) {P : Type*} [TopologicalSpace P] {Z : Set P} (hZ : IsCompact Z) {q p : P → ℝ → ι → ℝ} (y : ∀ z ∈ Z, Motion L T (q z) (p z))
    (cq : ContinuousOn (fun y : P × ℝ => q y.1 y.2) (Z ×ˢ Icc 0 T)) (cp : ContinuousOn (fun y : P × ℝ => p y.1 y.2) (Z ×ˢ Icc 0 T))
    {M₀ : P → ι → ι → ℂ} (c₀ : ContinuousOn M₀ Z) (even₀ : ∀ z ∈ Z, ∀ i j, M₀ z i j = M₀ z j i) (wide : ∀ z ∈ Z, ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ z i j).im * x j) :
    ∃ M c A, Flows L T Z q p M c A ∧ (∀ z ∈ Z, M z 0 = M₀ z ∧ c z 0 = 1 ∧ A z 0 = 0) ∧ (∀ z ∈ Z, ∀ s, c z s ≠ 0) ∧ ContinuousOn (fun y : P × ℝ => A y.1 y.2) (Z ×ˢ Icc 0 T) := by
  haveI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  obtain ⟨Q, cQ, atQ⟩ := longer T0 cq
  obtain ⟨P', cP, atP⟩ := longer T0 cp
  obtain ⟨M, cM, M0, even, dM, pos⟩ := widths_along o cQ cP (M₀ := Z.restrict M₀) (continuousOn_iff_continuous_restrict.mp c₀) (fun x => even₀ x x.2) fun x => wide x x.2
  obtain ⟨c, A, cc, cA, c0, A0, cn, dc, dA⟩ := rest_along o cQ cP cM
  have cM' := fill_cont cM (Icc 0 T)
  have eM : ∀ z (h : z ∈ Z), fill Z M z = fun s => M (⟨z, h⟩, s) := fun z h => fill_is M h
  have ec : ∀ z (h : z ∈ Z), fill Z c z = fun s => c (⟨z, h⟩, s) := fun z h => fill_is c h
  have eA : ∀ z (h : z ∈ Z), fill Z A z = fun s => A (⟨z, h⟩, s) := fun z h => fill_is A h
  obtain ⟨μ, μ0, hμ⟩ := floors (hZ.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))) (N := fun y i j => (fill Z M y.1 y.2 i j).im)
    (fun i j => Complex.continuous_im.comp_continuousOn (continuousOn_pi.mp (continuousOn_pi.mp cM' i) j)) fun y hy x x0 => by
      simp only [eM y.1 hy.1]
      exact pos _ x x0
  refine ⟨fill Z M, fill Z c, fill Z A, ⟨hZ, y, fun z hz => ?_, cq, cp, cM', fill_cont cc _, μ, μ0, fun z hz s hs => hμ (z, s) ⟨hz, hs⟩⟩, fun z hz => ?_, fun z hz s => ?_, fill_cont cA _⟩
  · refine ⟨fun s i j => ?_, fun s hs i j => ?_, fun s hs => ?_, fun s hs => ?_, μ, μ0, fun s hs => hμ (z, s) ⟨hz, hs⟩⟩
    · rw [eM z hz]
      exact even _ i j
    · rw [eM z hz, ← atQ ⟨z, hz⟩ s hs, ← atP ⟨z, hz⟩ s hs]
      exact dM _ s i j
    · rw [eM z hz, ec z hz, ← atQ ⟨z, hz⟩ s hs, ← atP ⟨z, hz⟩ s hs]
      exact dc _ s
    · rw [eA z hz, ← atQ ⟨z, hz⟩ s hs, ← atP ⟨z, hz⟩ s hs]
      exact dA _ s
  · rw [eM z hz, ec z hz, eA z hz]
    exact ⟨M0 ⟨z, hz⟩, c0 ⟨z, hz⟩, A0 ⟨z, hz⟩⟩
  · rw [ec z hz]
    exact cn _

end Packets
/-! ### Part D. An equation whose right side does not change too fast has a solution -/

section Solution
variable {E : Type*} [NormedAddCommGroup E]

/-- A map that halves all distances has a fixed point. -/
theorem fixed {Y : Type*} [MetricSpace Y] [CompleteSpace Y] (x : Y) {Φ : Y → Y} (half : ∀ u v, dist (Φ u) (Φ v) ≤ 1 / 2 * dist u v) : ∃ u, Φ u = u := by
  have step : ∀ n : ℕ, dist (Φ^[n] x) (Φ^[n + 1] x) ≤ dist x (Φ x) * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply' Φ (n + 1)]
      refine (half _ _).trans ?_
      rw [pow_succ]
      linarith
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) _ (by norm_num) step)
  have cΦ : Continuous Φ := (LipschitzWith.of_dist_le_mul (K := 1 / 2) fun u v => by simpa using half u v).continuous
  refine ⟨u, tendsto_nhds_unique ?_ (hu.comp (Filter.tendsto_add_atTop_nat 1))⟩
  refine ((cΦ.tendsto u).comp hu).congr fun n => ?_
  simp only [comp_apply, iterate_succ_apply']

variable [NormedSpace ℝ E]

/-- The integral of a growing exponential. -/
theorem grown {l : ℝ} (D t : ℝ) : ∫ s in (0 : ℝ)..t, D * (l * Real.exp (l * s)) = D * (Real.exp (l * t) - 1) := by
  have d : ∀ s, HasDerivAt (fun s => D * Real.exp (l * s)) (D * (l * Real.exp (l * s))) s := fun s => by
    have h := (((hasDerivAt_id s).const_mul l).exp).const_mul D
    exact h.congr_deriv (by simp only [id, mul_one]; ring)
  have c : Continuous fun s => D * (l * Real.exp (l * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (c.intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- With a falling weight in front, the integral is at most half as large as the distance `D`. -/
theorem halves [CompleteSpace E] {l : ℝ} {D : ℝ} (D0 : 0 ≤ D) {g h : ℝ → E} (cg : Continuous g) (ch : Continuous h) (near : ∀ r, ‖g r - h r‖ ≤ l * (Real.exp (2 * l * r) * D)) (a : E) {s : ℝ} (s0 : 0 ≤ s) :
    ‖Real.exp (-(2 * l * s)) • (a + ∫ r in (0 : ℝ)..s, g r) - Real.exp (-(2 * l * s)) • (a + ∫ r in (0 : ℝ)..s, h r)‖ ≤ 1 / 2 * D := by
  have b : ‖∫ r in (0 : ℝ)..s, (g r - h r)‖ ≤ 1 / 2 * D * (Real.exp (2 * l * s) - 1) := by
    rw [← grown]
    exact intervalIntegral.norm_integral_le_of_norm_le s0 (Filter.Eventually.of_forall fun r _ => (near r).trans_eq (by ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _), norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(2 * l * s)) * ‖∫ r in (0 : ℝ)..s, (g r - h r)‖ ≤ Real.exp (-(2 * l * s)) * (1 / 2 * D * Real.exp (2 * l * s)) :=
        mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (Real.exp_pos _).le
    _ = 1 / 2 * D * (Real.exp (-(2 * l * s)) * Real.exp (2 * l * s)) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The right side along a path `u`. The path is multiplied by a growing weight. -/
noncomputable def driven (f : E → E) (l : ℝ) {T : ℝ} (T0 : 0 ≤ T) (u : C(Icc 0 T, E)) (s : ℝ) : E := f (Real.exp (2 * l * s) • u (projIcc 0 T T0 s))

theorem driven_cont {f : E → E} (cf : Continuous f) (l : ℝ) {T : ℝ} (T0 : 0 ≤ T) (u : C(Icc 0 T, E)) : Continuous (driven f l T0 u) :=
  cf.comp ((by fun_prop : Continuous fun s : ℝ => Real.exp (2 * l * s)).smul (u.continuous.comp continuous_projIcc))

theorem driven_near {f : E → E} {l : ℝ} (l0 : 0 < l) (lip : ∀ x y, ‖f x - f y‖ ≤ l * ‖x - y‖) {T : ℝ} (T0 : 0 ≤ T) (u v : C(Icc 0 T, E)) (r : ℝ) : ‖driven f l T0 u r - driven f l T0 v r‖ ≤ l * (Real.exp (2 * l * r) * dist u v) := by
  refine (lip _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← dist_eq_norm]
  have h := ContinuousMap.dist_apply_le_dist (f := u) (g := v) (projIcc 0 T T0 r)
  gcongr

/-- The place `a` plus the integral of `g` from the start. -/
noncomputable def reach (a : E) (g : ℝ → E) (s : ℝ) : E := a + ∫ r in (0 : ℝ)..s, g r

theorem reach_slope [CompleteSpace E] (a : E) {g : ℝ → E} (cg : Continuous g) (s : ℝ) : HasDerivAt (reach a g) (g s) s :=
  (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 s) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).const_add a

theorem reach_cont [CompleteSpace E] (a : E) {g : ℝ → E} (cg : Continuous g) : Continuous (reach a g) := continuous_iff_continuousAt.mpr fun s => (reach_slope a cg s).continuousAt

/-- The equation in the form of an integral has a solution. -/
theorem balance [CompleteSpace E] {f : E → E} {l : ℝ} (l0 : 0 < l) (lip : ∀ x y, ‖f x - f y‖ ≤ l * ‖x - y‖) (cf : Continuous f) {T : ℝ} (T0 : 0 ≤ T) (a : E) :
    ∃ u : C(Icc 0 T, E), ∀ s : Icc 0 T, Real.exp (-(2 * l * s)) • reach a (driven f l T0 u) s = u s := by
  have cg := driven_cont cf l T0
  have cΦ : ∀ u, Continuous fun s : Icc 0 T => Real.exp (-(2 * l * s)) • reach a (driven f l T0 u) s := fun u =>
    (by fun_prop : Continuous fun s : Icc 0 T => Real.exp (-(2 * l * s))).smul ((reach_cont a (cg u)).comp continuous_subtype_val)
  let Φ : C(Icc 0 T, E) → C(Icc 0 T, E) := fun u => ⟨_, cΦ u⟩
  have half : ∀ u v, dist (Φ u) (Φ v) ≤ 1 / 2 * dist u v := fun u v => (ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr fun s => by
    rw [dist_eq_norm]
    exact halves dist_nonneg (cg u) (cg v) (driven_near l0 lip T0 u v) a s.2.1
  obtain ⟨u, hu⟩ := fixed (0 : C(Icc 0 T, E)) half
  exact ⟨u, fun s => DFunLike.congr_fun hu s⟩

/-- **A solution exists on `[0, T]`** if the right side changes at most `l` times as fast as the place. -/
theorem solution [CompleteSpace E] {f : E → E} {l : ℝ} (l0 : 0 < l) (lip : ∀ x y, ‖f x - f y‖ ≤ l * ‖x - y‖) {T : ℝ} (T0 : 0 ≤ T) (a : E) :
    ∃ y : ℝ → E, Continuous y ∧ y 0 = a ∧ ∀ s ∈ Icc 0 T, HasDerivAt y (f (y s)) s := by
  have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨l, l0.le⟩) fun u v => by rw [dist_eq_norm, dist_eq_norm]; exact lip u v).continuous
  obtain ⟨u, hu⟩ := balance l0 lip cf T0 a
  have cg := driven_cont cf l T0 u
  refine ⟨reach a (driven f l T0 u), reach_cont a cg, by rw [reach, intervalIntegral.integral_same, add_zero], fun s hs => (reach_slope a cg s).congr_deriv ?_⟩
  have h := hu ⟨s, hs⟩
  rw [driven, projIcc_of_mem T0 hs, ← h, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- **Two solutions that start close to each other stay close.** The right side has to change slowly only on a set `S` in which both stay. -/
theorem close {f : E → E} {S : Set E} {l : ℝ} (lip : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ l * ‖x - y‖) {T : ℝ} {y z : ℝ → E} (hy : ∀ s ∈ Icc 0 T, y s ∈ S ∧ HasDerivAt y (f (y s)) s) (hz : ∀ s ∈ Icc 0 T, z s ∈ S ∧ HasDerivAt z (f (z s)) s)
    {δ : ℝ} (δ0 : 0 < δ) (start : ‖y 0 - z 0‖ ≤ δ) : ∀ s ∈ Icc 0 T, ‖y s - z s‖ ≤ δ * Real.exp ((l + 1) * s) := by
  have d : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => y s - z s) (f (y s) - f (z s)) s := fun s hs => (hy s hs).2.sub (hz s hs).2
  have dB : ∀ s, HasDerivAt (fun s => δ * Real.exp ((l + 1) * s)) (δ * Real.exp ((l + 1) * s) * (l + 1)) s := fun s => by
    have h := (((hasDerivAt_id s).const_mul (l + 1)).exp).const_mul δ
    exact h.congr_deriv (by simp only [id, mul_one]; ring)
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun s => y s - z s) (fun s hs => (d s hs).continuousAt.continuousWithinAt) (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simpa using start) dB fun s hs e => ?_
  have hs' := Ico_subset_Icc_self hs
  refine (lip _ (hy s hs').1 _ (hz s hs').1).trans_lt ?_
  have e' : ‖y s - z s‖ = δ * Real.exp ((l + 1) * s) := e
  have pos : 0 < δ * Real.exp ((l + 1) * s) := by positivity
  rw [e']
  linarith

/-- Two solutions with the same start are the same. -/
theorem same {f : E → E} {S : Set E} {l : ℝ} (lip : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ l * ‖x - y‖) {T : ℝ} {y z : ℝ → E} (hy : ∀ s ∈ Icc 0 T, y s ∈ S ∧ HasDerivAt y (f (y s)) s) (hz : ∀ s ∈ Icc 0 T, z s ∈ S ∧ HasDerivAt z (f (z s)) s)
    (start : y 0 = z 0) : ∀ s ∈ Icc 0 T, y s = z s := fun s hs => by
  have h : ‖y s - z s‖ ≤ 0 := le_of_forall_pos_le_add fun ε ε0 => by
    have := close lip hy hz (δ := ε * Real.exp (-((l + 1) * s))) (by positivity) (by rw [start, sub_self, norm_zero]; positivity) s hs
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← zero_add ε] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Solution

/-! ### Part E. Hamilton's equations -/

section Cut
variable {ι : Type*} [Fintype ι]

/-- The nearest number in `[-r, r]`. -/
def clip (r a : ℝ) : ℝ := max (-r) (min r a)
/-- A place and a momentum, with each component cut off at `-r` and `r`. -/
def clips (r : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) := (fun i => clip r (z.1 i), fun i => clip r (z.2 i))

theorem clip_near (r a b : ℝ) : |clip r a - clip r b| ≤ |a - b| := by
  have h₁ := abs_max_sub_max_le_max (-r) (min r a) (-r) (min r b)
  have h₂ := abs_min_sub_min_le_max r a r b
  simp only [sub_self, abs_zero] at h₁ h₂
  exact (h₁.trans (max_le (abs_nonneg _) le_rfl)).trans (h₂.trans (max_le (abs_nonneg _) le_rfl))

theorem clip_le {r : ℝ} (r0 : 0 ≤ r) (a : ℝ) : |clip r a| ≤ r := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_is {r a : ℝ} (h : |a| ≤ r) : clip r a = a := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem clips_near (r : ℝ) (z w : (ι → ℝ) × (ι → ℝ)) : ‖clips r z - clips r w‖ ≤ ‖z - w‖ :=
  norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (clip_near r _ _).trans ((norm_le_pi_norm (z.1 - w.1) i).trans (norm_fst_le (z - w))),
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (clip_near r _ _).trans ((norm_le_pi_norm (z.2 - w.2) i).trans (norm_snd_le (z - w)))⟩

theorem clips_le {r : ℝ} (r0 : 0 ≤ r) (z : (ι → ℝ) × (ι → ℝ)) : ‖clips r z‖ ≤ r :=
  norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg r0).mpr fun _ => clip_le r0 _, (pi_norm_le_iff_of_nonneg r0).mpr fun _ => clip_le r0 _⟩

theorem clips_is {r : ℝ} {z : (ι → ℝ) × (ι → ℝ)} (h : ‖z‖ ≤ r) : clips r z = z :=
  Prod.ext (funext fun i => clip_is ((norm_le_pi_norm z.1 i).trans ((norm_fst_le z).trans h))) (funext fun i => clip_is ((norm_le_pi_norm z.2 i).trans ((norm_snd_le z).trans h)))

end Cut

section Histories
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The right side of Hamilton's equations at a place and a momentum. -/
noncomputable def field (L : Law ι W) (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) := (speed L z.2 z.1, fun i => -(1 / 2) * hill (ham L z.2) z.1 i)

theorem field_smooth {L : Law ι W} {n : ℕ} (o : L.Smooth n) : ContDiff ℝ 1 (field L) := by
  have a : ∀ i, ContDiff ℝ 1 fun z : (ι → ℝ) × (ι → ℝ) => speed L z.2 z.1 i := fun i => ((speed_both o i).of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)
  have b : ∀ i, ContDiff ℝ 1 fun z : (ι → ℝ) × (ι → ℝ) => -(1 / 2) * hill (ham L z.2) z.1 i := fun i => contDiff_const.mul ((slope_both (f := ham L) (ham_both o)).clm_apply contDiff_const)
  exact (contDiff_pi.mpr a).prodMk (contDiff_pi.mpr b)

/-- On a bounded set the right side of Hamilton's equations changes at most `l` times as fast as the place and the momentum. -/
theorem field_lip {L : Law ι W} {n : ℕ} (o : L.Smooth n) (r : ℝ) : ∃ l, 0 < l ∧ ∀ x ∈ Metric.closedBall 0 r, ∀ y ∈ Metric.closedBall 0 r, ‖field L x - field L y‖ ≤ l * ‖x - y‖ := by
  have s := field_smooth o
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (ι → ℝ) × (ι → ℝ)) r).exists_bound_of_continuousOn (s.continuous_fderiv le_rfl).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x hx y hy => ?_⟩
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun z _ => s.differentiable le_rfl z) (fun z hz => (hC z hz).trans (le_max_left _ _)) hy hx

omit [DecidableEq ι] in
/-- A path has a slope if each component has one. -/
theorem each {f : ℝ → ι → ℝ} {f' : ι → ℝ} {s : ℝ} : HasDerivAt f f' s ↔ ∀ i, HasDerivAt (fun s => f s i) (f' i) s := by
  refine ⟨fun h i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt s h, fun h => ?_⟩
  have := (hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt).hasDerivAt
  exact this.congr_deriv (funext fun i => by simp)

/-- A history is a solution of one equation for the place and the momentum together. -/
theorem motion_iff {L : Law ι W} {T : ℝ} {q p : ℝ → ι → ℝ} : Motion L T q p ↔ ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (q s, p s)) (field L (q s, p s)) s := by
  refine ⟨fun y s hs => (each.mpr (y.goes s hs)).prodMk (each.mpr (y.pushed s hs)), fun h => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · exact each.mp ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt s (h s hs))
  · exact each.mp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt s (h s hs))

theorem motion_bound {L : Law ι W} {T : ℝ} {q p : ℝ → ι → ℝ} (y : Motion L T q p) : ∃ r, 0 ≤ r ∧ ∀ s ∈ Icc 0 T, ‖(q s, p s)‖ ≤ r := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (y.cont.prodMk y.cont_p)
  exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩

/-- **There is only one history with a given start.** -/
theorem motion_one {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} {q p q' p' : ℝ → ι → ℝ} (y : Motion L T q p) (y' : Motion L T q' p') (hq : q 0 = q' 0) (hp : p 0 = p' 0) : ∀ s ∈ Icc 0 T, q s = q' s ∧ p s = p' s := fun s hs => by
  obtain ⟨r, -, hr⟩ := motion_bound y
  obtain ⟨r', -, hr'⟩ := motion_bound y'
  obtain ⟨l, -, lip⟩ := field_lip o (max r r')
  have h := same lip (y := fun s => (q s, p s)) (z := fun s => (q' s, p' s)) (fun s hs => ⟨mem_closedBall_zero_iff.mpr ((hr s hs).trans (le_max_left _ _)), motion_iff.mp y s hs⟩)
    (fun s hs => ⟨mem_closedBall_zero_iff.mpr ((hr' s hs).trans (le_max_right _ _)), motion_iff.mp y' s hs⟩) (Prod.ext hq hp) s hs
  exact Prod.ext_iff.mp h

/-- All solutions at once, for a right side that changes slowly everywhere. -/
theorem flow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : G → G} {l : ℝ} (l0 : 0 < l) (lip : ∀ x y, ‖f x - f y‖ ≤ l * ‖x - y‖) {T : ℝ} (T0 : 0 ≤ T) {Z : Set G} (hZ : IsCompact Z) :
    ∃ Y : Z × ℝ → G, Continuous Y ∧ ∀ z : Z, Y (z, 0) = z ∧ ∀ s ∈ Icc 0 T, HasDerivAt (fun s => Y (z, s)) (f (Y (z, s))) s := by
  haveI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨l, l0.le⟩) fun u v => by rw [dist_eq_norm, dist_eq_norm]; exact lip u v).continuous
  obtain ⟨y, cy, y0, dy⟩ := solution (f := fun u : C(Z, G) => (⟨fun x => f (u x), cf.comp u.continuous⟩ : C(Z, G))) l0 (fun u v => (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
    (lip (u x) (v x)).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u - v) x) l0.le)) T0 ⟨fun z : Z => (z : G), continuous_subtype_val⟩
  refine ⟨fun z => y z.2 z.1, spread cy, fun z => ⟨by simp only [y0]; rfl, fun s hs => slope_at (dy s hs) z⟩⟩

/-- **Near a history there are histories for all starts.** Around the start of a given history there is a ball of starts. From each of them a history goes on for the same time `T`. These histories are continuous in the start and the moment together, and they stay within the distance `ε` of the given one. -/
theorem near_starts {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (T0 : 0 ≤ T) {q₀ p₀ : ℝ → ι → ℝ} (y : Motion L T q₀ p₀) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∃ q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ, (∀ z ∈ Metric.closedBall (q₀ 0, p₀ 0) δ, Motion L T (q z) (p z) ∧ q z 0 = z.1 ∧ p z 0 = z.2 ∧ ∀ s ∈ Icc 0 T, ‖q z s - q₀ s‖ ≤ ε ∧ ‖p z s - p₀ s‖ ≤ ε) ∧
      ContinuousOn (fun y : ((ι → ℝ) × (ι → ℝ)) × ℝ => q y.1 y.2) (Metric.closedBall (q₀ 0, p₀ 0) δ ×ˢ Icc 0 T) ∧ ContinuousOn (fun y : ((ι → ℝ) × (ι → ℝ)) × ℝ => p y.1 y.2) (Metric.closedBall (q₀ 0, p₀ 0) δ ×ˢ Icc 0 T) := by
  obtain ⟨r, r0, hr⟩ := motion_bound y
  obtain ⟨l, l0, lip⟩ := field_lip o (r + 1)
  have r1 : 0 ≤ r + 1 := by linarith
  have lip' : ∀ x w, ‖field L (clips (r + 1) x) - field L (clips (r + 1) w)‖ ≤ l * ‖x - w‖ := fun x w =>
    (lip _ (mem_closedBall_zero_iff.mpr (clips_le r1 x)) _ (mem_closedBall_zero_iff.mpr (clips_le r1 w))).trans (mul_le_mul_of_nonneg_left (clips_near _ x w) l0.le)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 ε * Real.exp (-((l + 1) * T)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact mul_pos (lt_min one_pos ε0) (Real.exp_pos _)
  obtain ⟨Y, cY, hY⟩ := flow (f := fun x => field L (clips (r + 1) x)) l0 lip' T0 (isCompact_closedBall (q₀ 0, p₀ 0) δ)
  have near : ∀ z, ∀ s ∈ Icc 0 T, ‖Y (z, s) - (q₀ s, p₀ s)‖ ≤ min 1 ε := fun z s hs => by
    have h := close (S := univ) (fun x _ w _ => lip' x w) (y := fun s => Y (z, s)) (z := fun s => (q₀ s, p₀ s)) (fun s hs => ⟨mem_univ _, (hY z).2 s hs⟩)
      (fun s hs => ⟨mem_univ _, by rw [clips_is ((hr s hs).trans (by linarith))]; exact motion_iff.mp y s hs⟩) δ0 (by simp only [(hY z).1]; exact mem_closedBall_iff_norm.mp z.2) s hs
    refine h.trans ?_
    have m0 : 0 < min 1 ε := lt_min one_pos ε0
    rw [hδ, mul_assoc, ← Real.exp_add]
    refine mul_le_of_le_one_right m0.le (Real.exp_le_one_iff.mpr ?_)
    nlinarith [hs.2]
  have moves : ∀ z, Motion L T (fun s => (Y (z, s)).1) fun s => (Y (z, s)).2 := fun z => motion_iff.mpr fun s hs => by
    have h := (hY z).2 s hs
    have b : ‖Y (z, s)‖ ≤ r + 1 := by
      have h₁ := norm_le_norm_add_norm_sub' (Y (z, s)) (q₀ s, p₀ s)
      have h₂ := (near z s hs).trans (min_le_left _ _)
      have h₃ := hr s hs
      linarith
    rw [clips_is b] at h
    exact h
  refine ⟨δ, δ0, fill _ fun y => (Y y).1, fill _ fun y => (Y y).2, fun z hz => ?_, fill_cont (continuous_fst.comp cY) _, fill_cont (continuous_snd.comp cY) _⟩
  rw [fill_is _ hz, fill_is _ hz]
  refine ⟨moves ⟨z, hz⟩, by simp only [(hY _).1], by simp only [(hY _).1], fun s hs => ?_⟩
  have h := (near ⟨z, hz⟩ s hs).trans (min_le_right _ _)
  exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩

/-! ### Part F. Families of starts -/

/-- **Histories depend continuously on the start.** `Z` is a set of starts, and from each of them a history goes on for the time `T`. Then these histories are continuous in the start and the moment together. -/
theorem starts_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((ι → ℝ) × (ι → ℝ))} {q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ} (y : ∀ z ∈ Z, Motion L T (q z) (p z) ∧ q z 0 = z.1 ∧ p z 0 = z.2) :
    ContinuousOn (fun y : ((ι → ℝ) × (ι → ℝ)) × ℝ => q y.1 y.2) (Z ×ˢ Icc 0 T) ∧ ContinuousOn (fun y : ((ι → ℝ) × (ι → ℝ)) × ℝ => p y.1 y.2) (Z ×ˢ Icc 0 T) := by
  have main : ∀ x ∈ Z ×ˢ Icc 0 T, ContinuousWithinAt (fun y : ((ι → ℝ) × (ι → ℝ)) × ℝ => q y.1 y.2) (Z ×ˢ Icc 0 T) x ∧ ContinuousWithinAt (fun y : ((ι → ℝ) × (ι → ℝ)) × ℝ => p y.1 y.2) (Z ×ˢ Icc 0 T) x := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    obtain ⟨m, a, b⟩ := y z hz
    obtain ⟨δ, δ0, q', p', h, cq, cp⟩ := near_starts o T0 m one_pos
    rw [a, b] at h cq cp
    have nb : Metric.closedBall z δ ×ˢ univ ∈ 𝓝 (z, s) := prod_mem_nhds (Metric.closedBall_mem_nhds z δ0) Filter.univ_mem
    have agree : ∀ x ∈ (Z ×ˢ Icc 0 T) ∩ Metric.closedBall z δ ×ˢ univ, q x.1 x.2 = q' x.1 x.2 ∧ p x.1 x.2 = p' x.1 x.2 := fun x hx => by
      obtain ⟨m₁, a₁, b₁⟩ := y x.1 hx.1.1
      obtain ⟨m₂, a₂, b₂, -⟩ := h x.1 hx.2.1
      exact motion_one o m₁ m₂ (a₁.trans a₂.symm) (b₁.trans b₂.symm) x.2 hx.1.2
    have me : (z, s) ∈ (Z ×ˢ Icc 0 T) ∩ Metric.closedBall z δ ×ˢ univ := ⟨⟨hz, hs⟩, Metric.mem_closedBall_self δ0.le, mem_univ _⟩
    have sub : (Z ×ˢ Icc 0 T) ∩ Metric.closedBall z δ ×ˢ univ ⊆ Metric.closedBall z δ ×ˢ Icc 0 T := fun x hx => ⟨hx.2.1, hx.1.2⟩
    exact ⟨(continuousWithinAt_inter nb).mp (((cq (z, s) (sub me)).mono sub).congr (fun x hx => (agree x hx).1) (agree _ me).1),
      (continuousWithinAt_inter nb).mp (((cp (z, s) (sub me)).mono sub).congr (fun x hx => (agree x hx).2) (agree _ me).2)⟩
  exact ⟨fun x hx => (main x hx).1, fun x hx => (main x hx).2⟩

/-- **A family of histories with packets for every closed and bounded set of starts.** The only thing asked of the starts is that from each of them a history goes on for the time `T`. -/
theorem flows_starts {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z) (y : ∀ z ∈ Z, ∃ q p, Motion L T q p ∧ q 0 = z.1 ∧ p 0 = z.2)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ q p M c A, Flows L T Z q p M c A ∧ ∀ z ∈ Z, q z 0 = z.1 ∧ p z 0 = z.2 ∧ M z 0 = M₀ ∧ c z 0 = 1 ∧ A z 0 = 0 := by
  choose! q p h using y
  obtain ⟨cq, cp⟩ := starts_cont o T0 h
  obtain ⟨M, c, A, F, start, -⟩ := flows_exist o T0 hZ (fun z hz => (h z hz).1) cq cp (M₀ := fun _ => M₀) continuousOn_const (fun _ _ => even₀) fun _ _ => wide
  exact ⟨q, p, M, c, A, F, fun z hz => ⟨(h z hz).2.1, (h z hz).2.2, start z hz⟩⟩

/-- **Near every history there is a family of histories with packets.** The starts fill a ball around the start of the given history, and all histories stay within the distance `ε` of it. -/
theorem flows_near {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (T0 : 0 ≤ T) {q₀ p₀ : ℝ → ι → ℝ} (y : Motion L T q₀ p₀) {ε : ℝ} (ε0 : 0 < ε)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ δ, 0 < δ ∧ ∃ q p M c A, Flows L T (Metric.closedBall (q₀ 0, p₀ 0) δ) q p M c A ∧
      ∀ z ∈ Metric.closedBall (q₀ 0, p₀ 0) δ, (q z 0 = z.1 ∧ p z 0 = z.2 ∧ M z 0 = M₀ ∧ c z 0 = 1 ∧ A z 0 = 0) ∧ ∀ s ∈ Icc 0 T, ‖q z s - q₀ s‖ ≤ ε ∧ ‖p z s - p₀ s‖ ≤ ε := by
  obtain ⟨δ, δ0, q, p, h, cq, cp⟩ := near_starts o T0 y ε0
  obtain ⟨M, c, A, F, start, -⟩ := flows_exist o T0 (isCompact_closedBall _ δ) (fun z hz => (h z hz).1) cq cp (M₀ := fun _ => M₀) continuousOn_const (fun _ _ => even₀) fun _ _ => wide
  exact ⟨δ, δ0, q, p, M, c, A, F, fun z hz => ⟨⟨(h z hz).2.1, (h z hz).2.2.1, start z hz⟩, (h z hz).2.2.2⟩⟩

end Histories

#print axioms gather
#print axioms spread
#print axioms slope_at
#print axioms sums
#print axioms factors
#print axioms lift_cont
#print axioms linears
#print axioms linear_kept
#print axioms shapes
#print axioms floors
#print axioms slopes_along
#print axioms rate_along
#print axioms widths_along
#print axioms rest_along
#print axioms fill_is
#print axioms fill_cont
#print axioms longer
#print axioms flows_exist
#print axioms fixed
#print axioms grown
#print axioms halves
#print axioms driven_cont
#print axioms driven_near
#print axioms reach_slope
#print axioms reach_cont
#print axioms balance
#print axioms solution
#print axioms close
#print axioms same
#print axioms clip_near
#print axioms clip_le
#print axioms clip_is
#print axioms clips_near
#print axioms clips_le
#print axioms clips_is
#print axioms field_smooth
#print axioms field_lip
#print axioms each
#print axioms motion_iff
#print axioms motion_bound
#print axioms motion_one
#print axioms flow
#print axioms near_starts
#print axioms starts_cont
#print axioms flows_starts
#print axioms flows_near
end Familypackets
