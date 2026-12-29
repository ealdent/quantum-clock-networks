import Criterion
import Mathlib.Analysis.Real.Cardinality

/- One question comes back, another does not. How are the two kinds spread in one universe? -/
namespace AllOrNone
open Typical Untold Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- The states that come back along the times `s`. -/
def Along (V : ℝ → J →ₗᵢ[ℂ] J) (s : ℕ → ℝ) : Submodule ℂ J where
  carrier := {x | Tendsto (fun n => V (s n) x) atTop (𝓝 x)}
  add_mem' := fun {x y} hx hy => by
    have := Tendsto.add hx hy
    exact this.congr fun n => (map_add _ _ _).symm
  zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact tendsto_const_nhds
  smul_mem' := fun z x hx => by
    have := Tendsto.const_smul hx z
    exact this.congr fun n => (map_smul _ _ _).symm

theorem mem {s : ℕ → ℝ} {x : J} : x ∈ Along V s ↔ Tendsto (fun n => V (s n) x) atTop (𝓝 x) := Iff.rfl

/-- What keeps a space of states, together with its adjoint, commutes with the projection to it. -/
theorem commute (M : Submodule ℂ J) [M.HasOrthogonalProjection] {T T' : J → J} (sub : ∀ x y, T (x - y) = T x - T y) (ad : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T' y⟫_ℂ) (h : ∀ m ∈ M, T m ∈ M) (h' : ∀ m ∈ M, T' m ∈ M) (x : J) :
    M.starProjection (T x) = T (M.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (Submodule.starProjection_apply_mem _ _)) fun m hm => ?_
  rw [← sub, ad]
  exact Submodule.starProjection_inner_eq_zero _ _ (h' m hm)

variable (w : World V ι U H ψ)
include w

theorem swapT (a b : ℝ) (x : J) : V a (V b x) = V b (V a x) := by rw [← w.add, ← w.add, add_comm]

/-- What the step `V t` changes. -/
def change (V : ℝ → J →ₗᵢ[ℂ] J) (t : ℝ) (x : J) : J := V t x - x

omit w in
theorem change_le (t : ℝ) (x : J) : ‖change V t x‖ ≤ 2 * ‖x‖ := by
  have := norm_sub_le (V t x) x
  rw [(V t).norm_map] at this
  unfold change; linarith

omit w in
theorem change_add (t : ℝ) (x y : J) (z : ℂ) : change V t (y + z • x) = change V t y + z • change V t x := by
  unfold change; rw [map_add, map_smul, smul_sub]; abel

theorem change_comm (s t : ℝ) (x : J) : change V s (change V t x) = change V t (change V s x) := by
  unfold change; rw [map_sub, map_sub, swapT w s t]; abel

omit w in
/-- The product of two changes of `x` is at most as large as what both together do to `x`. -/
theorem change_inner (s t : ℝ) (x : J) : ‖⟪change V s x, change V t x⟫_ℂ‖ ≤ ‖x‖ * ‖change V s (change V t x)‖ := by
  have e : ⟪change V s x, change V t x⟫_ℂ = -⟪V s x, change V s (change V t x)⟫_ℂ := by
    show ⟪V s x - x, change V t x⟫_ℂ = -⟪V s x, V s (change V t x) - change V t x⟫_ℂ
    rw [inner_sub_left, inner_sub_right, (V s).inner_map_map]; ring
  rw [e, norm_neg, ← (V s).norm_map x]
  exact norm_inner_le_norm _ _

omit w in
theorem change_self (t : ℝ) (x : J) : ‖change V t x‖ ^ 2 = -2 * RCLike.re ⟪x, change V t x⟫_ℂ := by
  have a := norm_add_sq (𝕜 := ℂ) x (change V t x)
  have b : x + change V t x = V t x := by unfold change; abel
  rw [b, (V t).norm_map] at a
  linarith

/-- **Room for few.** Let finitely many steps, one for each number `ε` in `F`, change `y + ε x` hardly at all, but each of them changes `x` by at least `η`. Then `F` has at most `(4 ‖x‖ ^ 2 + 1) / η ^ 2` members. -/
theorem room (x y : J) (F : Finset ℝ) {η : ℝ} (η0 : 0 < η) (h : ∀ δ > 0, ∀ ε ∈ F, ∃ t, ‖change V t (y + (ε : ℂ) • x)‖ ≤ δ ∧ η ≤ ‖change V t x‖) : F.card * η ^ 2 ≤ 4 * ‖x‖ ^ 2 + 1 := by
  classical
  -- Different numbers in `F` are at least `g` apart.
  obtain ⟨g, g0, hg⟩ : ∃ g > 0, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → g ≤ |a - b| := by
    by_cases ne : F.offDiag.Nonempty
    · obtain ⟨p, hp, mn⟩ := F.offDiag.exists_min_image (fun p => |p.1 - p.2|) ne
      have := (Finset.mem_offDiag.mp hp).2.2
      exact ⟨_, abs_pos.mpr (sub_ne_zero.mpr this), fun a ha b hb n => mn (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, n⟩)⟩
    · exact ⟨1, one_pos, fun a ha b hb n => absurd ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, n⟩⟩ ne⟩
  let N : ℝ := F.card
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  let δ := g / (4 * (N ^ 2 * ‖x‖ + 1))
  have δ0 : 0 < δ := by positivity
  choose! t small big using fun ε (hε : ε ∈ F) => h δ δ0 ε hε
  let v : ℝ → J := fun ε => change V (t ε) x
  -- The changes of `x` are nearly at right angles to each other.
  have right : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → N ^ 2 * ‖⟪v a, v b⟫_ℂ‖ ≤ 1 := fun a ha b hb n => by
    have e : ((a : ℂ) - b) • change V (t a) (v b) = change V (t b) (change V (t a) (y + (a : ℂ) • x)) - change V (t a) (change V (t b) (y + (b : ℂ) • x)) := by
      rw [change_add, change_add, change_add, change_add, change_comm w (t b) (t a), change_comm w (t b) (t a), sub_smul]; abel
    have l : g * ‖change V (t a) (v b)‖ ≤ 4 * δ := by
      have h₁ := (change_le (V := V) (t b) (change V (t a) (y + (a : ℂ) • x))).trans (mul_le_mul_of_nonneg_left (small a ha) zero_le_two)
      have h₂ := (change_le (V := V) (t a) (change V (t b) (y + (b : ℂ) • x))).trans (mul_le_mul_of_nonneg_left (small b hb) zero_le_two)
      have h₃ : ‖((a : ℂ) - b) • change V (t a) (v b)‖ ≤ 4 * δ := by rw [e]; exact (norm_sub_le _ _).trans (by linarith)
      rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₃
      exact (mul_le_mul_of_nonneg_right (hg a ha b hb n) (norm_nonneg _)).trans h₃
    have l' : (N ^ 2 * ‖x‖ + 1) * ‖change V (t a) (v b)‖ ≤ 1 := by
      have : 4 * δ * (N ^ 2 * ‖x‖ + 1) = g := by show 4 * (g / (4 * (N ^ 2 * ‖x‖ + 1))) * _ = g; field_simp
      refine le_of_mul_le_mul_left ?_ g0
      calc g * ((N ^ 2 * ‖x‖ + 1) * ‖change V (t a) (v b)‖) = (g * ‖change V (t a) (v b)‖) * (N ^ 2 * ‖x‖ + 1) := by ring
        _ ≤ 4 * δ * (N ^ 2 * ‖x‖ + 1) := mul_le_mul_of_nonneg_right l (by positivity)
        _ = g * 1 := by rw [this, mul_one]
    have i := change_inner (V := V) (t a) (t b) x
    calc N ^ 2 * ‖⟪v a, v b⟫_ℂ‖ ≤ N ^ 2 * (‖x‖ * ‖change V (t a) (v b)‖) := mul_le_mul_of_nonneg_left i (by positivity)
      _ ≤ (N ^ 2 * ‖x‖ + 1) * ‖change V (t a) (v b)‖ := by nlinarith [norm_nonneg (change V (t a) (v b))]
      _ ≤ 1 := l'
  -- Compare `x` with half their sum.
  let σ := ∑ a ∈ F, ‖v a‖ ^ 2
  have s₁ : RCLike.re ⟪x, ∑ a ∈ F, v a⟫_ℂ = -(σ / 2) := by
    rw [inner_sum, map_sum]
    have : ∀ a ∈ F, RCLike.re ⟪x, v a⟫_ℂ = -(1 / 2) * ‖v a‖ ^ 2 := fun a _ => by rw [change_self]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    show _ = -((∑ a ∈ F, ‖v a‖ ^ 2) / 2); ring
  have s₂ : ‖∑ a ∈ F, v a‖ ^ 2 ≤ σ + 1 := by
    have e : ‖∑ a ∈ F, v a‖ ^ 2 = ∑ a ∈ F, ∑ b ∈ F, RCLike.re ⟪v a, v b⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [inner_sum, map_sum]
    have one : ∀ a ∈ F, ∑ b ∈ F, RCLike.re ⟪v a, v b⟫_ℂ ≤ ‖v a‖ ^ 2 + ∑ b ∈ F, 1 / N ^ 2 := fun a ha => by
      have Np : 0 < N ^ 2 := by have : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩); positivity
      rw [← Finset.add_sum_erase _ _ ha, inner_self_eq_norm_sq (𝕜 := ℂ)]
      refine add_le_add_left ((Finset.sum_le_sum fun b hb => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a F) fun _ _ _ => by positivity)) _
      rw [le_div_iff₀ Np, mul_comm]
      have := right a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
      exact (mul_le_mul_of_nonneg_left (RCLike.re_le_norm _) Np.le).trans this
    rw [e]
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    refine add_le_add_left ?_ _
    show N * (N * (1 / N ^ 2)) ≤ 1
    rcases eq_or_lt_of_le N0 with z | p
    · rw [← z]; norm_num
    · exact le_of_eq (by field_simp)
  have pos := norm_add_sq (𝕜 := ℂ) x (((1 / 2 : ℝ) : ℂ) • ∑ a ∈ F, v a)
  have r : ∀ z : ℂ, RCLike.re (((1 / 2 : ℝ) : ℂ) * z) = 1 / 2 * RCLike.re z := fun z => Complex.re_ofReal_mul _ _
  rw [inner_smul_right, r, s₁, norm_smul, mul_pow, Complex.norm_real] at pos
  have low : F.card * η ^ 2 ≤ σ := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun a ha => pow_le_pow_left₀ η0.le (big a ha) 2
  have p0 : 0 ≤ ‖x + ((1 / 2 : ℝ) : ℂ) • ∑ a ∈ F, v a‖ ^ 2 := by positivity
  have half : ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [pos, half] at p0
  linarith

/-- **Two states and their sums.** If `y + ε x` comes back along some times and `x` does not, then `ε` is one of countably many numbers. -/
theorem few (x y : J) : {ε : ℝ | ∃ s, y + (ε : ℂ) • x ∈ Along V s ∧ x ∉ Along V s}.Countable := by
  let B : ℕ → Set ℝ := fun m => {ε : ℝ | ∀ δ > 0, ∃ t, ‖change V t (y + (ε : ℂ) • x)‖ ≤ δ ∧ 1 / ((m : ℝ) + 1) ≤ ‖change V t x‖}
  have fin : ∀ m, (B m).Finite := fun m => by
    by_contra inf
    have η0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt ((4 * ‖x‖ ^ 2 + 1) / (1 / ((m : ℝ) + 1)) ^ 2)
    obtain ⟨F, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf M
    have := room w x y F η0 fun δ δ0 ε hε => sub hε δ δ0
    rw [div_lt_iff₀ (by positivity)] at hM
    rw [card] at this
    linarith
  refine (Set.countable_iUnion fun m => (fin m).countable).mono fun ε ⟨s, hs, n⟩ => ?_
  rw [mem, Metric.tendsto_atTop] at n
  push_neg at n
  obtain ⟨η, η0, hn⟩ := n
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt η0
  refine Set.mem_iUnion.mpr ⟨m, fun δ δ0 => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mem.mp hs) δ δ0
  obtain ⟨n, h₁, h₂⟩ := hn N
  refine ⟨s n, ?_, ?_⟩
  · have := hN n h₁; rw [dist_eq_norm] at this; exact this.le
  · rw [dist_eq_norm] at h₂; exact hm.le.trans h₂

/-- Among the sums of finitely many states there is one that comes back only when all of them do. -/
theorem one (F : Finset J) : ∃ u ∈ Submodule.span ℂ (F : Set J), ∀ s, u ∈ Along V s → ∀ x ∈ F, x ∈ Along V s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, fun s _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x F _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε ∉ {ε : ℝ | ∃ s, u + (ε : ℂ) • x ∈ Along V s ∧ x ∉ Along V s} := by
      by_contra n
      push_neg at n
      exact Cardinal.not_countable_real ((few w x u).mono fun ε _ => n ε)
    rw [Finset.coe_insert]
    refine ⟨u + (ε : ℂ) • x, Submodule.add_mem _ (Submodule.span_mono (Set.subset_insert _ _) hu) (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))), fun s hs => ?_⟩
    have hx : x ∈ Along V s := by by_contra q; exact hε ⟨s, hs, q⟩
    have := Submodule.sub_mem _ hs (Submodule.smul_mem _ (ε : ℂ) hx)
    rw [add_sub_cancel_right] at this
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact h s this y hy

omit w in
theorem inside {c : Fin k → D} {s : ℕ → ℝ} (h : ∀ i, ι (c i) ∈ Along V s) {x : D} (hx : x ∈ Yes c) : ι x ∈ Along V s := by
  refine Submodule.span_induction (p := fun x _ => ι x ∈ Along V s) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩; exact h j
  · show ι 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ a b; show ι (x + y) ∈ _; rw [map_add]; exact Submodule.add_mem _ a b
  · intro z x _ a; show ι (z • x) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem yes {c : Fin k → D} {x : D} (h : asked V ι c 0 (ι x) = ι x) : x ∈ Yes c := by
  have e : (LinearMap.range (put ι c).toLinearMap).starProjection (ι x) = ι x := by
    rw [← h]
    show _ = V 0 ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-0) (ι x)))
    rw [neg_zero, w.none, w.none, h]
  obtain ⟨v, hv⟩ := Submodule.starProjection_eq_self_iff.mp e
  have hv' : ι (v : D) = ι x := hv
  rw [← ι.injective hv']
  exact v.2

omit w in
theorem size (u v : J) : ‖swap u u - swap v v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have e : (swap u u - swap v v) z = ⟪u, z⟫_ℂ • (u - v) + ⟪u - v, z⟫_ℂ • v := by
    rw [ContinuousLinearMap.sub_apply, swap_apply, swap_apply, inner_sub_left, sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have a := mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) u z) (norm_nonneg (u - v))
  have b := mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) (u - v) z) (norm_nonneg v)
  linarith

omit w in
theorem follow {m : ℕ} {f : ℕ → Fin m → J} {v : Fin m → J} (l : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (v i))) : Tendsto (fun n => ∑ i, swap (f n i) (f n i)) atTop (𝓝 (∑ i, swap (v i) (v i))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun n => ∑ i, (‖f n i‖ + ‖v i‖) * ‖f n i - v i‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_)
  · rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => size _ _)
  · have := tendsto_finset_sum Finset.univ fun i _ => ((l i).norm.add_const ‖v i‖).mul (tendsto_iff_norm_sub_tendsto_zero.mp (l i))
    simpa using this

/-- If all "yes" states come back along some times, the question comes back. -/
theorem back {c : Fin k → D} {s : ℕ → ℝ} (h : ∀ i, ι (c i) ∈ Along V s) : Tendsto (fun n => asked V ι c (s n)) atTop (𝓝 (asked V ι c 0)) := by
  obtain ⟨m, b, -, -, fix, p⟩ := parts w c
  have hb : ∀ i, Tendsto (fun n => V (s n) (ι (b i))) atTop (𝓝 (V 0 (ι (b i)))) := fun i => by
    rw [w.none]; exact mem.mp (inside h (yes w (fix i 0).1))
  have e : (fun n => asked V ι c (s n)) = fun n => ∑ i, swap (V (s n) (ι (b i))) (V (s n) (ι (b i))) := funext fun n => p (s n)
  rw [e, p 0]
  exact follow (f := fun n i => V (s n) (ι (b i))) (v := fun i => V 0 (ι (b i))) hb

/-- If a question comes back, then all its "yes" states come back together. -/
theorem returns {c : Fin k → D} (nf : ¬Far V ι c) : ∃ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop ∧ ∀ i, ι (c i) ∈ Along V s := by
  unfold Far at nf
  push_neg at nf
  choose t ht ht' using fun n : ℕ => nf (1 / ((n : ℝ) + 1)) (by positivity) n
  let K := LinearMap.range (put ι c).toLinearMap
  haveI : FiniteDimensional ℂ K := LinearMap.finiteDimensional_range _
  haveI : ProperSpace K := FiniteDimensional.proper ℂ K
  -- What the first question makes of the "yes" states of the others stays bounded, so a part of it settles.
  let q : ℕ → Fin k → K := fun n i => K.orthogonalProjection (V (t n) (ι (c i)))
  have bd : ∀ n, q n ∈ Metric.closedBall (0 : Fin k → K) (∑ i, ‖c i‖) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i => ?_
    refine (K.norm_orthogonalProjection_apply_le _).trans ?_
    rw [(V (t n)).norm_map, ι.norm_map]
    exact Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨a, -, φ, mono, lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bd
  have E0 : ∀ x, asked V ι c 0 x = K.starProjection x := fun x => by
    show V 0 (K.starProjection (V (-0) x)) = _
    rw [neg_zero, w.none, w.none]
  have near : ∀ n i, ‖V (t n) (ι (c i)) - q n i‖ ≤ 1 / ((n : ℝ) + 1) * ‖c i‖ := fun n i => by
    have yes : asked V ι c (t n) (V (t n) (ι (c i))) = V (t n) (ι (c i)) := by
      show V (t n) (K.starProjection (V (-t n) (V (t n) (ι (c i))))) = _
      have own : ι (c i) ∈ K := ⟨⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
      rw [← w.add, neg_add_cancel, w.none, Submodule.starProjection_eq_self_iff.mpr own]
    have e : V (t n) (ι (c i)) - q n i = (asked V ι c (t n) - asked V ι c 0) (V (t n) (ι (c i))) := by
      rw [ContinuousLinearMap.sub_apply, yes, E0]; rfl
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(V (t n)).norm_map, ι.norm_map]
    exact mul_le_mul_of_nonneg_right (ht' n) (norm_nonneg _)
  have settle : ∀ i, Tendsto (fun n => V (t (φ n)) (ι (c i))) atTop (𝓝 (a i : J)) := fun i => by
    have l₁ : Tendsto (fun n => ((q (φ n) i : K) : J)) atTop (𝓝 (a i : J)) := (continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.mp lim) i)
    have l₂ : Tendsto (fun n => V (t (φ n)) (ι (c i)) - q (φ n) i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => near (φ n) i) ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).mul_const ‖c i‖
      rw [zero_mul] at this
      exact this.comp mono.tendsto_atTop
    have := l₂.add l₁
    rw [zero_add] at this
    exact this.congr fun n => sub_add_cancel _ _
  -- Two late times of this part differ by a time along which all "yes" states nearly come back.
  have pick : ∀ N : ℕ, ∃ x : ℝ, (N : ℝ) ≤ |x| ∧ ∀ i, ‖V x (ι (c i)) - ι (c i)‖ ≤ 1 / ((N : ℝ) + 1) := fun N => by
    have ev : ∀ᶠ n in atTop, ∀ i, ‖V (t (φ n)) (ι (c i)) - a i‖ < 1 / ((N : ℝ) + 1) / 2 := by
      rw [eventually_all]
      intro i
      have := tendsto_iff_norm_sub_tendsto_zero.mp (settle i)
      exact this.eventually_lt_const (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp ev
    obtain ⟨L, hL⟩ := exists_nat_ge ((N : ℝ) + |t (φ M)|)
    let n := max M L
    have big : (L : ℝ) ≤ |t (φ n)| := by
      have h₁ : (L : ℝ) ≤ (φ n : ℕ) := by exact_mod_cast (le_max_right M L).trans mono.le_apply
      exact h₁.trans (ht (φ n)).le
    refine ⟨t (φ n) - t (φ M), ?_, fun i => ?_⟩
    · have := abs_sub_abs_le_abs_sub (t (φ n)) (t (φ M))
      linarith
    · have e : ‖V (t (φ n) - t (φ M)) (ι (c i)) - ι (c i)‖ = ‖V (t (φ n)) (ι (c i)) - V (t (φ M)) (ι (c i))‖ := by
        rw [← (V (t (φ M))).norm_map, map_sub, ← w.add, add_sub_cancel]
      rw [e]
      have h₁ := hM n (le_max_left _ _) i
      have h₂ := hM M le_rfl i
      have := norm_sub_le_norm_sub_add_norm_sub (V (t (φ n)) (ι (c i))) (a i : J) (V (t (φ M)) (ι (c i)))
      rw [norm_sub_rev (a i : J)] at this
      linarith
  choose s hs hs' using pick
  refine ⟨s, tendsto_atTop_mono hs tendsto_natCast_atTop_atTop, fun i => ?_⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun N => hs' N i) tendsto_one_div_add_atTop_nhds_zero_nat)

theorem not_far {c : Fin k → D} {s : ℕ → ℝ} (inf : Tendsto (fun n => |s n|) atTop atTop) (h : ∀ i, ι (c i) ∈ Along V s) : ¬Far V ι c := fun ⟨η, η0, T, f⟩ => by
  have a := (tendsto_iff_norm_sub_tendsto_zero.mp (back w h)).eventually_lt_const η0
  obtain ⟨n, h₁, h₂⟩ := (a.and (inf.eventually_gt_atTop T)).exists
  exact lt_asymm h₁ (f _ h₂)

/-- **All or none.** Take any universe with an energy operator, and all questions with finitely many "yes" states. If one of them does not come back, then near every question there is one that does not come back. More is true: on a suitable
    straight line through any question all but countably many do not come back. -/
theorem spread {m : ℕ} {c₁ : Fin m → D} (f : Far V ι c₁) (k : ℕ) :
    Dense {c : Fin (k + 1) → D | Far V ι c} ∧ ∃ d : Fin (k + 1) → D, ∀ c : Fin (k + 1) → D, {ε : ℝ | ¬Far V ι (fun i => c i + (ε : ℂ) • d i)}.Countable := by
  classical
  -- One state that does not come back.
  obtain ⟨u, hu, h⟩ := one w (Finset.univ.image fun i => ι (c₁ i))
  obtain ⟨x, rfl⟩ : ∃ x : D, ι x = u := by
    have : Submodule.span ℂ ((Finset.univ.image fun i => ι (c₁ i) : Finset J) : Set J) ≤ LinearMap.range ι.toLinearMap := Submodule.span_le.mpr fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨c₁ i, rfl⟩
    exact this hu
  have away : ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → ι x ∉ Along V s := fun s inf hs =>
    not_far w inf (fun i => h s hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) f
  let d : Fin (k + 1) → D := fun _ => x
  have cnt : ∀ c : Fin (k + 1) → D, {ε : ℝ | ¬Far V ι (fun i => c i + (ε : ℂ) • d i)}.Countable := fun c => by
    refine (few w (ι x) (ι (c 0))).mono fun ε hε => ?_
    obtain ⟨s, inf, hs⟩ := returns w hε
    exact ⟨s, by have := hs 0; simpa only [map_add, map_smul] using this, away s inf⟩
  refine ⟨fun c => ?_, d, cnt⟩
  refine mem_closure_iff_nhds.mpr fun O hO => ?_
  have t : Continuous fun ε : ℝ => fun i => c i + (ε : ℂ) • d i := by fun_prop
  have O' : (fun ε : ℝ => fun i => c i + (ε : ℂ) • d i) ⁻¹' O ∈ 𝓝 (0 : ℝ) := t.continuousAt.preimage_mem_nhds (by simpa using hO)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.mp O'
  obtain ⟨ε, hε, g⟩ : ∃ ε ∈ Metric.ball (0 : ℝ) δ, Far V ι fun i => c i + (ε : ℂ) • d i := by
    by_contra n
    push_neg at n
    have co : (Metric.ball (0 : ℝ) δ).Countable := (cnt c).mono fun ε hε => n ε hε
    rw [Real.ball_eq_Ioo] at co
    have := Cardinal.mk_Ioo_real (show 0 - δ < 0 + δ by linarith)
    have l := Cardinal.le_aleph0_iff_set_countable.mpr co
    rw [this] at l
    exact absurd l (not_le.mpr Cardinal.aleph0_lt_continuum)
  exact ⟨_, hδ hε, g⟩

/-- **Time for ever: from almost every question, or from none.** Take any universe with an energy operator. The readings of a question come without order and without numbers, and only the differences between them are known. There are two cases.
    Either no time at all fits the readings of any question with finitely many "yes" states. Or near every such question there is one whose readings fit one time, and every other time that fits them is the same up to the zero point, the
    unit and the direction. -/
theorem all_or_none :
    (∀ (m : ℕ) (c : Fin m → D) (R : Type) (t : R → ℝ), Function.Bijective t → ¬∃ κ t', Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t') ∨
      ∀ k, Dense {c : Fin (k + 1) → D | ∀ (R : Type) (t : R → ℝ), Function.Bijective t → (∃ κ, Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t) ∧
        ∀ (κ : ℝ) (t' : R → ℝ), Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' → ∃ a s : ℝ, s ≠ 0 ∧ ∀ r, t' r = a + s * t r} := by
  by_cases h : ∃ (m : ℕ) (c : Fin m → D), Far V ι c
  · obtain ⟨m, c₁, f⟩ := h
    exact Or.inr fun k => (spread w f k).1.mono fun c hc R t bij => untold w hc bij fun _ => rfl
  · push_neg at h
    exact Or.inl fun m c R t bij q => h m c ((Criterion.exactly w c bij).mp q)

#print axioms room
#print axioms few
#print axioms one
#print axioms returns
#print axioms spread
#print axioms all_or_none
end AllOrNone
