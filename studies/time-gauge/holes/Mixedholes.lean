import Heavystates

/- **A state without time whose edges are a sum of finitely many quick waves is the sum of the waves of its stories, and in each of them the content follows Schrödinger's equation.**

`Everyinside` and `Heavyroad` ask whether a given story is in a state. Here the stories are read off from the state itself.

**The states.** A solution of the equation without time is fixed by its values on two edges of the rectangle of sizes. Let these values be a sum of quick waves, each with its own momentum and with an amplitude that changes slowly (`mixture`). The momenta and the amplitudes are free. An error `ε` is allowed on the edges.

**What is proved.**
* The state is the sum of the waves of the stories that begin with these amplitudes, on the whole rectangle, up to an error with the mean square `C (ε ^ 2 + 1 / κ ^ 2)` (`mixture`). In each story the content follows Schrödinger's equation along the paths of its own black holes.
* `Mixedanswers` adds the questions. The answer to any question about the content, with fixed ranges of the two sizes of space, is the sum of the answers in the single stories (`answers`). For given momenta the states fix the stories for large `κ` (`only_these`).

What this does not show. There are finitely many waves. Their amplitudes stay the same while `κ` grows, and at each pair of sizes their momenta are different. The solutions `σ` of the equation of Hamilton and Jacobi are smooth on the rectangle. At the same sizes the content can have different ages in different stories. What the equation itself leaves out is listed in `Anyinside`. -/
namespace Mixedholes
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Heavyroad Heavystates Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section energy
variable [CompleteSpace W]

/-- **What enters and what leaves.** `D` solves the equation with the energy `V` and the source `ρ`. The squares on the far edges are at most the squares on the near edges and the square of the source, times a number that depends on `V` only through its relative slope `μ`. -/
theorem energy_edges {T c₀ c₁ μ : ℝ} (T0 : 0 < T) (c01 : c₀ ≤ c₁) (μ0 : 0 ≤ μ) {V V' : ℝ → ℝ → W →L[ℂ] W}
    (Vc : Continuous fun p : ℝ × ℝ => V p.1 p.2) (Vc' : Continuous fun p : ℝ × ℝ => V' p.1 p.2)
    (dV : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (V s) (V' s c) c) (self : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, adjoint (V s c) = V s c)
    (pos : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∀ x, 0 ≤ (⟪x, V s c x⟫_ℂ).re)
    (grow : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∀ x, (⟪x, V' s c x⟫_ℂ).re ≤ μ * (⟪x, V s c x⟫_ℂ).re)
    {D u ρ : ℝ → ℝ → W} (Dc : Continuous fun p : ℝ × ℝ => D p.1 p.2) (uc : Continuous fun p : ℝ × ℝ => u p.1 p.2) (ρc : Continuous fun p : ℝ × ℝ => ρ p.1 p.2)
    (dD : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (D s) (u s c) c) (du : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => u s c) (-(V s c (D s c)) - ρ s c) s) :
    (∫ c in c₀..c₁, ‖u T c‖ ^ 2) + ∫ s in (0 : ℝ)..T, (⟪D s c₁, V s c₁ (D s c₁)⟫_ℂ).re ≤
      Real.exp (1 + μ * (c₁ - c₀)) * ((T * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖ρ s c‖ ^ 2) + ((∫ c in c₀..c₁, ‖u 0 c‖ ^ 2) + ∫ s in (0 : ℝ)..T, (⟪D s c₀, V s c₀ (D s c₀)⟫_ℂ).re)) := by
  let w : ℝ → ℝ → ℝ := fun s c => Real.exp (-(s / T) - μ * (c - c₀))
  let N : ℝ → ℝ → ℝ := fun s c => (⟪D s c, V s c (D s c)⟫_ℂ).re
  have wc : Continuous fun p : ℝ × ℝ => w p.1 p.2 := by fun_prop
  have VD : Continuous fun p : ℝ × ℝ => V p.1 p.2 (D p.1 p.2) := Vc.clm_apply Dc
  have VD' : Continuous fun p : ℝ × ℝ => V' p.1 p.2 (D p.1 p.2) := Vc'.clm_apply Dc
  have Nc : Continuous fun p : ℝ × ℝ => N p.1 p.2 := Complex.continuous_re.comp (Dc.inner VD)
  have dws : ∀ s c, HasDerivAt (fun s => w s c) (w s c * (-(1 / T))) s := fun s c => by
    have := (((hasDerivAt_id s).div_const T).neg.sub_const (μ * (c - c₀))).exp
    exact this
  have dwc : ∀ s c, HasDerivAt (fun c => w s c) (w s c * (-(μ * 1))) c := fun s c => by
    have := ((((hasDerivAt_id c).sub_const c₀).const_mul μ).const_sub (-(s / T))).exp
    exact this
  have w1 : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, w s c ≤ 1 := fun s hs c hc => by
    refine Real.exp_le_one_iff.mpr ?_
    have a : 0 ≤ s / T := div_nonneg hs.1 T0.le
    have b : 0 ≤ μ * (c - c₀) := mul_nonneg μ0 (sub_nonneg.mpr hc.1)
    linarith
  have key := outflow (A := fun s c => w s c * ‖u s c‖ ^ 2) (A' := fun s c => w s c * (-(1 / T)) * ‖u s c‖ ^ 2 + w s c * (2 * (⟪u s c, -(V s c (D s c)) - ρ s c⟫_ℂ).re))
    (B := fun s c => w s c * N s c) (B' := fun s c => w s c * (-(μ * 1)) * N s c + w s c * ((⟪D s c, V' s c (D s c)⟫_ℂ).re + 2 * (⟪u s c, V s c (D s c)⟫_ℂ).re))
    (R := fun s c => T * ‖ρ s c‖ ^ 2) T0.le c01 (wc.mul (uc.norm.pow 2))
    (((wc.mul continuous_const).mul (uc.norm.pow 2)).add (wc.mul (continuous_const.mul (Complex.continuous_re.comp (uc.inner (VD.neg.sub ρc))))))
    (wc.mul Nc) (((wc.mul continuous_const).mul Nc).add (wc.mul ((Complex.continuous_re.comp (Dc.inner VD')).add (continuous_const.mul (Complex.continuous_re.comp (uc.inner VD)))))) (continuous_const.mul (ρc.norm.pow 2))
    (fun s hs c hc => (dws s c).mul (slope_square (du s hs c hc)))
    (fun s hs c hc => (dwc s c).mul (slope_energy (dD s hs c hc) (dV s hs c hc) (self s (Ioo_subset_Icc_self hs) c (Ioo_subset_Icc_self hc))))
    (fun s hs c hc => absorbs T0 (Real.exp_pos _).le (w1 s (Ioo_subset_Icc_self hs) c (Ioo_subset_Icc_self hc)) (V s c) (V' s c) (D s c) (u s c) (ρ s c) (grow s (Ioo_subset_Icc_self hs) c (Ioo_subset_Icc_self hc) (D s c)))
  set E := Real.exp (-1 - μ * (c₁ - c₀)) with hE
  have lowc : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ s, Continuous (f s) := fun hf s => hf.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have lows : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ c, Continuous fun s => f s c := fun hf c => hf.comp (by fun_prop : Continuous fun s : ℝ => (s, c))
  have un : Continuous fun p : ℝ × ℝ => ‖u p.1 p.2‖ ^ 2 := uc.norm.pow 2
  have un' : ∀ s, Continuous fun c => ‖u s c‖ ^ 2 := fun s => lowc (f := fun s c => ‖u s c‖ ^ 2) un s
  have wn : ∀ s, Continuous fun c => w s c * ‖u s c‖ ^ 2 := fun s => lowc (f := fun s c => w s c * ‖u s c‖ ^ 2) (wc.mul un) s
  have Nn : ∀ c, Continuous fun s => N s c := fun c => lows (f := N) Nc c
  have wN : ∀ c, Continuous fun s => w s c * N s c := fun c => lows (f := fun s c => w s c * N s c) (wc.mul Nc) c
  have l : c₀ ∈ Icc c₀ c₁ := left_mem_Icc.mpr c01
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have p1 : (E * ∫ c in c₀..c₁, ‖u T c‖ ^ 2) - ∫ c in c₀..c₁, ‖u 0 c‖ ^ 2 ≤ ∫ c in c₀..c₁, (w T c * ‖u T c‖ ^ 2 - w 0 c * ‖u 0 c‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((continuous_const.mul (un' T)).intervalIntegrable _ _) ((un' 0).intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on c01 (((continuous_const.mul (un' T)).sub (un' 0)).intervalIntegrable _ _) (((wn T).sub (wn 0)).intervalIntegrable _ _) fun c hc => ?_
    refine sub_le_sub (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) (mul_le_of_le_one_left (by positivity) (w1 0 l₀ c hc))
    rw [div_self T0.ne']
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 c₀) μ0
    linarith
  have p2 : (E * ∫ s in (0 : ℝ)..T, N s c₁) - ∫ s in (0 : ℝ)..T, N s c₀ ≤ ∫ s in (0 : ℝ)..T, (w s c₁ * N s c₁ - w s c₀ * N s c₀) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((continuous_const.mul (Nn c₁)).intervalIntegrable _ _) ((Nn c₀).intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on T0.le (((continuous_const.mul (Nn c₁)).sub (Nn c₀)).intervalIntegrable _ _) (((wN c₁).sub (wN c₀)).intervalIntegrable _ _) fun s hs => ?_
    refine sub_le_sub (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pos s hs c₁ (right_mem_Icc.mpr c01) _)) (mul_le_of_le_one_left (pos s hs c₀ l _) (w1 s hs c₀ l))
    have : s / T ≤ 1 := (div_le_one T0).mpr hs.2
    linarith
  have all : E * ((∫ c in c₀..c₁, ‖u T c‖ ^ 2) + ∫ s in (0 : ℝ)..T, N s c₁) ≤ (T * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖ρ s c‖ ^ 2) + ((∫ c in c₀..c₁, ‖u 0 c‖ ^ 2) + ∫ s in (0 : ℝ)..T, N s c₀) := by
    have k := (add_le_add p1 p2).trans key
    simp only [intervalIntegral.integral_const_mul] at k
    linarith
  have inv : Real.exp (1 + μ * (c₁ - c₀)) * E = 1 := by
    rw [hE, ← Real.exp_add, show 1 + μ * (c₁ - c₀) + (-1 - μ * (c₁ - c₀)) = 0 by ring, Real.exp_zero]
  calc _ = Real.exp (1 + μ * (c₁ - c₀)) * (E * ((∫ c in c₀..c₁, ‖u T c‖ ^ 2) + ∫ s in (0 : ℝ)..T, N s c₁)) := by rw [← mul_assoc, inv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left all (Real.exp_pos _).le

end energy

/-- **A wave that almost solves the equation without time.** `V` is its slope in `c`, and `R` is the term that is left over. `R` is at most `N`. -/
structure Nearly (κ : ℝ) (e : ℝ → ℝ → ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ N : ℝ) (U V R : ℝ → ℝ → W) : Prop where
  whole : Continuous fun p : ℝ × ℝ => U p.1 p.2
  whole' : Continuous fun p : ℝ × ℝ => V p.1 p.2
  rest : Continuous fun p : ℝ × ℝ => R p.1 p.2
  along : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (U s) (V s c) c
  inward : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => V s c) (-(pull κ e h s c (U s c)) + R s c) s
  small : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖R s c‖ ≤ N

/-- A sum of waves that almost solve the equation almost solves it. -/
theorem Nearly.sum {ι : Type*} [Fintype ι] {κ : ℝ} {e : ℝ → ℝ → ℝ} {h : ℝ → ℝ → W →L[ℂ] W} {T c₀ c₁ : ℝ} {N : ι → ℝ} {U V R : ι → ℝ → ℝ → W} (n : ∀ i, Nearly κ e h T c₀ c₁ (N i) (U i) (V i) (R i)) :
    Nearly κ e h T c₀ c₁ (∑ i, N i) (fun s c => ∑ i, U i s c) (fun s c => ∑ i, V i s c) (fun s c => ∑ i, R i s c) where
  whole := continuous_finset_sum _ fun i _ => (n i).whole
  whole' := continuous_finset_sum _ fun i _ => (n i).whole'
  rest := continuous_finset_sum _ fun i _ => (n i).rest
  along := fun s hs c hc => HasDerivAt.fun_sum fun i _ => (n i).along s hs c hc
  inward := fun s hs c hc => by
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (n i).inward s hs c hc).congr_deriv ?_
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, map_sum]
  small := fun s hs c hc => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (n i).small s hs c hc)

section close
variable [CompleteSpace W] {κ T c₀ c₁ δ M M' E E' N ε : ℝ} {e e' : ℝ → ℝ → ℝ} {h h' : ℝ → ℝ → W →L[ℂ] W} {U V R Ψ G : ℝ → ℝ → W}

theorem nearly {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc : ℝ → ℝ → W} (κ : ℝ) (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (p : Plain σ σs σc χ χs χc χsc) (m : Matter e e' h h' T c₀ c₁ δ M M' E')
    (hN : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖χsc s c‖ ≤ N) : Nearly κ e h T c₀ c₁ N (wave κ σ χ) (waveC κ σ σc χ χc) (fun s c => turn (κ * σ s c) • χsc s c) where
  whole := p.wave κ
  whole' := p.waveC κ
  rest := (p.tu κ).smul p.b₃
  along := fun _ hs _ hc => wave_c o hs hc
  inward := fun _ hs _ hc => waveC_s o p m hs hc
  small := fun s hs c hc => by
    rw [norm_smul, turn_norm, one_mul]
    exact hN s hs c hc

omit [CompleteSpace W] in
theorem high (κ1 : 1 ≤ κ) {s c : ℝ} (he : |e s c| ≤ E) (hh : ‖h s c‖ ≤ M) (x : W) : (⟪x, pull κ e h s c x⟫_ℂ).re ≤ κ ^ 2 * (1 + E + M) * ‖x‖ ^ 2 := by
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have a : (⟪x, pull κ e h s c x⟫_ℂ).re = κ * (κ * ‖x‖ ^ 2 - (κ * e s c * ‖x‖ ^ 2 + (⟪x, h s c x⟫_ℂ).re)) := by
    show (⟪x, (κ : ℂ) • ((κ : ℂ) • x - total κ e h s c x)⟫_ℂ).re = _
    rw [inner_smul_right, inner_sub_right, inner_smul_right, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, total_mean]
    norm_cast
  have x2 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have M0 : 0 ≤ M := (norm_nonneg _).trans hh
  have b := (abs_le.mp (mean_le (h s c) x)).1
  have c1 := mul_le_mul_of_nonneg_right hh x2
  have c2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp he).1 κ0.le) x2
  have c3 : M * ‖x‖ ^ 2 ≤ κ * M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left M0 κ1) x2
  rw [a]
  calc _ ≤ κ * (κ * (1 + E + M) * ‖x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ κ0.le
        linarith
    _ = _ := by ring

/-- A number that bounds the error. It does not depend on `κ`, on `ε` or on the state. -/
noncomputable def worst (T c₀ c₁ δ M M' E E' N : ℝ) : ℝ := (c₁ - c₀) * (2 / δ * (Real.exp (1 + 2 * (E' + M') / δ * (c₁ - c₀)) * (T * (T * ((c₁ - c₀) * N ^ 2)) + (2 + E + M))))

/-- **A state that is close to such a wave on the two near edges is close to it on the whole rectangle.** -/
theorem close (T0 : 0 < T) (c01 : c₀ ≤ c₁) (κ1 : 1 ≤ κ) (δ0 : 0 < δ) (big : 2 * M ≤ κ * δ) (m : Matter e e' h h' T c₀ c₁ δ M M' E') (hE : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, |e s c| ≤ E)
    (n : Nearly κ e h T c₀ c₁ N U V R) (so : Timeless κ (total κ e h) T c₀ c₁ Ψ G)
    (edge : ∫ s in (0 : ℝ)..T, ‖Ψ s c₀ - U s c₀‖ ^ 2 ≤ ε ^ 2) (start : ∫ c in c₀..c₁, ‖G 0 c - V 0 c‖ ^ 2 ≤ κ ^ 2 * ε ^ 2) :
    ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - U s c‖ ^ 2 ≤ worst T c₀ c₁ δ M M' E E' N * (ε ^ 2 + 1 / κ ^ 2) := by
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have l : c₀ ∈ Icc c₀ c₁ := left_mem_Icc.mpr c01
  have E0 : 0 ≤ E' := (abs_nonneg _).trans (m.b_e' 0 l₀ c₀ l)
  have E1 : 0 ≤ E := (abs_nonneg _).trans (hE 0 l₀ c₀ l)
  have M0 : 0 ≤ M' := (norm_nonneg _).trans (m.b_h' 0 l₀ c₀ l)
  have M1 : 0 ≤ M := (norm_nonneg _).trans (m.b_h 0 l₀ c₀ l)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (n.small 0 l₀ c₀ l)
  have tc : Continuous fun p : ℝ × ℝ => total κ e h p.1 p.2 := ((continuous_const.mul m.c_e).smul continuous_const).add m.c_h
  have tc' : Continuous fun p : ℝ × ℝ => total κ e' h' p.1 p.2 := ((continuous_const.mul m.c_e').smul continuous_const).add m.c_h'
  have Vc : Continuous fun p : ℝ × ℝ => pull κ e h p.1 p.2 := (continuous_const.sub tc).const_smul (κ : ℂ)
  have Vc' : Continuous fun p : ℝ × ℝ => pull' κ e' h' p.1 p.2 := tc'.neg.const_smul (κ : ℂ)
  have μ0 : 0 ≤ 2 * (E' + M') / δ := by positivity
  have Dc := so.whole.sub n.whole
  have uc := so.whole'.sub n.whole'
  have lo := fun s (hs : s ∈ Icc 0 T) c (hc : c ∈ Icc c₀ c₁) x => low (x := x) κ0 big (m.room s hs c hc) (m.b_h s hs c hc)
  have col : ∀ c, Continuous fun s => Ψ s c - U s c := fun c => by
    have := Dc.comp (Continuous.prodMk_left c)
    exact this
  have Vd : ∀ c, Continuous fun s => (⟪Ψ s c - U s c, pull κ e h s c (Ψ s c - U s c)⟫_ℂ).re := fun c => by
    have := Complex.continuous_re.comp ((col c).inner (𝕜 := ℂ) ((Vc.comp (Continuous.prodMk_left c)).clm_apply (col c)))
    exact this
  have u0 : Continuous fun c => ‖G 0 c - V 0 c‖ ^ 2 := by
    have := (uc.norm.pow 2).comp (Continuous.prodMk_right (0 : ℝ))
    exact this
  have q : Continuous fun p : ℝ × ℝ => ‖R p.1 p.2‖ ^ 2 := n.rest.norm.pow 2
  have first : ∫ s in (0 : ℝ)..T, (⟪Ψ s c₀ - U s c₀, pull κ e h s c₀ (Ψ s c₀ - U s c₀)⟫_ℂ).re ≤ κ ^ 2 * (1 + E + M) * ε ^ 2 := by
    refine (intervalIntegral.integral_mono_on T0.le ((Vd c₀).intervalIntegrable _ _) ((continuous_const.mul ((col c₀).norm.pow 2)).intervalIntegrable _ _) fun s hs => high κ1 (hE s hs c₀ l) (m.b_h s hs c₀ l) _).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left edge (by positivity)
  set K := Real.exp (1 + 2 * (E' + M') / δ * (c₁ - c₀)) with hK
  have one : ∀ c ∈ Icc c₀ c₁, ∫ s in (0 : ℝ)..T, ‖Ψ s c - U s c‖ ^ 2 ≤ 2 / δ * (K * (T * (T * ((c₁ - c₀) * N ^ 2)) + (2 + E + M))) * (ε ^ 2 + 1 / κ ^ 2) := fun c hc => by
    have sub : Icc c₀ c ⊆ Icc c₀ c₁ := Icc_subset_Icc_right hc.2
    have sub' : Ioo c₀ c ⊆ Ioo c₀ c₁ := Ioo_subset_Ioo_right hc.2
    have key := energy_edges (V := pull κ e h) (V' := pull' κ e' h') (D := fun s c => Ψ s c - U s c) (u := fun s c => G s c - V s c) (ρ := R)
      T0 hc.1 μ0 Vc Vc'
      (fun s hs c hc => ((((m.e_c s hs c (sub' hc)).const_mul κ).smul_const (ContinuousLinearMap.id ℂ W)).add (m.h_c s hs c (sub' hc))).const_sub _ |>.const_smul (κ : ℂ))
      (fun s hs c hc => by
        have i : adjoint (1 : W →L[ℂ] W) = 1 := star_one _
        have i' : adjoint (ContinuousLinearMap.id ℂ W) = ContinuousLinearMap.id ℂ W := star_one _
        rw [pull, total, map_smulₛₗ, map_sub, map_smulₛₗ, map_add, m.self s hs c (sub hc), ← Complex.coe_smul, map_smulₛₗ, i, i']
        simp only [Complex.conj_ofReal])
      (fun s hs c hc x => le_trans (by positivity) (lo s hs c (sub hc) x))
      (fun s hs c hc x => grow κ1 δ0 M0 big (m.room s hs c (sub hc)) (m.b_h s hs c (sub hc)) (m.b_e' s hs c (sub hc)) (m.b_h' s hs c (sub hc)) x)
      Dc uc n.rest
      (fun s hs c hc => (so.along s (Ioo_subset_Icc_self hs) c (sub' hc)).sub (n.along s (Ioo_subset_Icc_self hs) c (sub' hc)))
      (fun s hs c hc => ((so.inward s hs c (sub' hc)).sub (n.inward s hs c (sub' hc))).congr_deriv (by
        show -((κ : ℂ) • ((κ : ℂ) • Ψ s c - total κ e h s c (Ψ s c))) - (-((κ : ℂ) • ((κ : ℂ) • U s c - total κ e h s c (U s c))) + R s c) =
          -((κ : ℂ) • ((κ : ℂ) • (Ψ s c - U s c) - total κ e h s c (Ψ s c - U s c))) - R s c
        rw [map_sub]
        module))
    have far : κ * (κ * δ / 2) * ∫ s in (0 : ℝ)..T, ‖Ψ s c - U s c‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, (⟪Ψ s c - U s c, pull κ e h s c (Ψ s c - U s c)⟫_ℂ).re := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on T0.le ((continuous_const.mul ((col c).norm.pow 2)).intervalIntegrable _ _) ((Vd c).intervalIntegrable _ _) fun s hs => lo s hs c hc _
    have inn : Continuous fun s => ∫ x in c₀..c, ‖R s x‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖R s c‖ ^ 2) q _ _
    have src : ∫ s in (0 : ℝ)..T, ∫ x in c₀..c, ‖R s x‖ ^ 2 ≤ T * ((c₁ - c₀) * N ^ 2) := by
      refine (intervalIntegral.integral_mono_on T0.le (inn.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun s hs => ?_).trans (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
      have ro : Continuous fun x => ‖R s x‖ ^ 2 := by
        have := q.comp (Continuous.prodMk_right s)
        exact this
      refine (intervalIntegral.integral_mono_on hc.1 (ro.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x hx => pow_le_pow_left₀ (norm_nonneg _) (n.small s hs x (sub hx)) 2).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hc.2 _) (by positivity)
    have begin' : ∫ x in c₀..c, ‖G 0 x - V 0 x‖ ^ 2 ≤ κ ^ 2 * ε ^ 2 :=
      (intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2 (Filter.Eventually.of_forall fun x => by positivity) (u0.intervalIntegrable _ _)).trans start
    have pu : 0 ≤ ∫ x in c₀..c, ‖G T x - V T x‖ ^ 2 := intervalIntegral.integral_nonneg hc.1 fun _ _ => by positivity
    have exps : Real.exp (1 + 2 * (E' + M') / δ * (c - c₀)) ≤ K := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 c₀) μ0
      linarith
    have pos : 0 ≤ T * ((c₁ - c₀) * N ^ 2) := mul_nonneg T0.le (mul_nonneg (sub_nonneg.mpr c01) (by positivity))
    have rhs : (T * ∫ s in (0 : ℝ)..T, ∫ x in c₀..c, ‖R s x‖ ^ 2) + ((∫ x in c₀..c, ‖G 0 x - V 0 x‖ ^ 2) + ∫ s in (0 : ℝ)..T, (⟪Ψ s c₀ - U s c₀, pull κ e h s c₀ (Ψ s c₀ - U s c₀)⟫_ℂ).re) ≤ T * (T * ((c₁ - c₀) * N ^ 2)) + κ ^ 2 * ε ^ 2 * (2 + E + M) := by
      have := mul_le_mul_of_nonneg_left src T0.le
      linarith
    have tot : κ * (κ * δ / 2) * ∫ s in (0 : ℝ)..T, ‖Ψ s c - U s c‖ ^ 2 ≤ K * (T * (T * ((c₁ - c₀) * N ^ 2)) + κ ^ 2 * ε ^ 2 * (2 + E + M)) := by
      refine (far.trans (le_add_of_nonneg_left pu)).trans (key.trans ((mul_le_mul_of_nonneg_left rhs (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right exps (add_nonneg (mul_nonneg T0.le pos) (by positivity)))))
    have a1 : (T * (T * ((c₁ - c₀) * N ^ 2))) ≤ T * (T * ((c₁ - c₀) * N ^ 2)) * (1 + κ ^ 2 * ε ^ 2) := le_mul_of_one_le_right (mul_nonneg T0.le pos) (by nlinarith [sq_nonneg (κ * ε)])
    have a2 : κ ^ 2 * ε ^ 2 * (2 + E + M) ≤ (2 + E + M) * (1 + κ ^ 2 * ε ^ 2) := by nlinarith
    have K0 : 0 < K := Real.exp_pos _
    have fin : κ * (κ * δ / 2) * ∫ s in (0 : ℝ)..T, ‖Ψ s c - U s c‖ ^ 2 ≤ κ * (κ * δ / 2) * (2 / δ * (K * (T * (T * ((c₁ - c₀) * N ^ 2)) + (2 + E + M))) * (ε ^ 2 + 1 / κ ^ 2)) := by
      refine tot.trans ((mul_le_mul_of_nonneg_left (add_le_add a1 a2) K0.le).trans (le_of_eq ?_))
      field_simp
      ring
    exact le_of_mul_le_mul_left fin (by positivity)
  have nn : Continuous fun p : ℝ × ℝ => ‖Ψ p.1 p.2 - U p.1 p.2‖ ^ 2 := Dc.norm.pow 2
  rw [swap (f := fun s c => ‖Ψ s c - U s c‖ ^ 2) nn T0.le c01]
  have inn : Continuous fun c => ∫ s in (0 : ℝ)..T, ‖Ψ s c - U s c‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun c s => ‖Ψ s c - U s c‖ ^ 2) (nn.comp continuous_swap) _ _
  refine (intervalIntegral.integral_mono_on c01 (inn.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) one).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul, worst]
  ring

end close
/-- **The matter on a rectangle of sizes.** `κ e` is its mean energy and `h` the rest. `e'` and `h'` are their slopes in `c`. The mean energy leaves the part `δ` of `κ`. -/
structure Filling (e e' : ℝ → ℝ → ℝ) (h h' : ℝ → ℝ → W →L[ℂ] W) [CompleteSpace W] (T c₀ c₁ δ : ℝ) : Prop where
  c_e : ContinuousOn (fun p : ℝ × ℝ => e p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_e' : ContinuousOn (fun p : ℝ × ℝ => e' p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_h : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_h' : ContinuousOn (fun p : ℝ × ℝ => h' p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  e_c : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (e s) (e' s c) c
  h_c : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (h s) (h' s c) c
  self : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, adjoint (h s c) = h s c
  room : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, e s c ≤ 1 - δ

section mixture
variable [CompleteSpace W] {ι : Type*} {T c₀ c₁ δ : ℝ} {e e' : ℝ → ℝ → ℝ} {h h' : ℝ → ℝ → W →L[ℂ] W}
  {σ σs σc σsc σcc : ι → ℝ → ℝ → ℝ} {χ χs χc χsc χ' χs' χc' χsc' : ι → ℝ → ℝ → W}

theorem Filling.held (f : Filling e e' h h' T c₀ c₁ δ) (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) :
    ∃ M M' E E' : ℝ, 0 ≤ M ∧ Matter (hold T c₀ c₁ e) (hold T c₀ c₁ e') (hold T c₀ c₁ h) (hold T c₀ c₁ h') T c₀ c₁ δ M M' E' ∧ ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, |hold T c₀ c₁ e s c| ≤ E := by
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := k.exists_bound_of_continuousOn f.c_h
  obtain ⟨M', hM'⟩ := k.exists_bound_of_continuousOn f.c_h'
  obtain ⟨E, hE⟩ := k.exists_bound_of_continuousOn f.c_e
  obtain ⟨E', hE'⟩ := k.exists_bound_of_continuousOn f.c_e'
  have io := @Ioo_subset_Icc_self ℝ _ 0 T
  have io' := @Ioo_subset_Icc_self ℝ _ c₀ c₁
  exact ⟨M, M', E, E', (norm_nonneg _).trans (hM (0, c₀) ⟨left_mem_Icc.mpr T0, left_mem_Icc.mpr c01⟩),
    ⟨hold_cont T0 c01 f.c_e, hold_cont T0 c01 f.c_e', hold_cont T0 c01 f.c_h, hold_cont T0 c01 f.c_h',
      fun s hs c hc => by rw [hold_eq (io hs) (io' hc)]; exact hold_c (io hs) hc (f.e_c s hs c hc), fun s hs c hc => by rw [hold_eq (io hs) (io' hc)]; exact hold_c (io hs) hc (f.h_c s hs c hc),
      fun s hs c hc => by rw [hold_eq hs hc]; exact f.self s hs c hc, fun s hs c hc => by rw [hold_eq hs hc]; exact f.room s hs c hc, fun s hs c hc => by rw [hold_eq hs hc]; exact hM (s, c) ⟨hs, hc⟩,
      fun s hs c hc => by rw [hold_eq hs hc]; exact hE' (s, c) ⟨hs, hc⟩, fun s hs c hc => by rw [hold_eq hs hc]; exact hM' (s, c) ⟨hs, hc⟩⟩,
    fun s hs c hc => by rw [hold_eq hs hc]; exact hE (s, c) ⟨hs, hc⟩⟩

omit [CompleteSpace W] in
theorem plain_held {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc : ℝ → ℝ → W} (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) :
    Plain (hold T c₀ c₁ σ) (hold T c₀ c₁ σs) (hold T c₀ c₁ σc) (hold T c₀ c₁ χ) (hold T c₀ c₁ χs) (hold T c₀ c₁ χc) (hold T c₀ c₁ χsc) :=
  ⟨hold_cont T0 c01 o.c_σ, hold_cont T0 c01 o.c_σs, hold_cont T0 c01 o.c_σc, hold_cont T0 c01 o.c_χ, hold_cont T0 c01 o.c_χs, hold_cont T0 c01 o.c_χc, hold_cont T0 c01 o.c_χsc⟩

omit [CompleteSpace W] in
theorem wave_held (κ : ℝ) {σ : ℝ → ℝ → ℝ} {χ : ℝ → ℝ → W} {s c : ℝ} (hs : s ∈ Icc 0 T) (hc : c ∈ Icc c₀ c₁) : wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c = wave κ σ χ s c := by
  simp only [Heavyroad.wave, hold_eq hs hc]

omit [CompleteSpace W] in
theorem waveC_held (κ : ℝ) {σ σc : ℝ → ℝ → ℝ} {χ χc : ℝ → ℝ → W} {s c : ℝ} (hs : s ∈ Icc 0 T) (hc : c ∈ Icc c₀ c₁) : waveC κ (hold T c₀ c₁ σ) (hold T c₀ c₁ σc) (hold T c₀ c₁ χ) (hold T c₀ c₁ χc) s c = waveC κ σ σc χ χc s c := by
  simp only [waveC, Heavyroad.wave, hold_eq hs hc]

omit [CompleteSpace W] in
theorem timeless_held {κ : ℝ} {Ψ G : ℝ → ℝ → W} : Timeless κ (total κ (hold T c₀ c₁ e) (hold T c₀ c₁ h)) T c₀ c₁ Ψ G ↔ Timeless κ (total κ e h) T c₀ c₁ Ψ G := by
  have same : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, total κ (hold T c₀ c₁ e) (hold T c₀ c₁ h) s c = total κ e h s c := fun s hs c hc => by
    simp only [total, hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]
  constructor
  · intro so
    exact ⟨so.whole, so.whole', so.along, fun s hs c hc => by rw [← same s hs c hc]; exact so.inward s hs c hc⟩
  · intro so
    exact ⟨so.whole, so.whole', so.along, fun s hs c hc => by rw [same s hs c hc]; exact so.inward s hs c hc⟩

variable [Fintype ι]

/-- **The equation without time has a solution for any such values on the edges**, and for every `κ`. By `Twoedges.only_one` it is the only one. -/
theorem there_is (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (f : Filling e e' h h' T c₀ c₁ δ) (o : ∀ i, Ride e h T c₀ c₁ (σ i) (σs i) (σc i) (σsc i) (χ i) (χs i) (χc i) (χsc i)) (κ : ℝ) :
    ∃ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, wave κ (σ i) (χ i) s c₀) ∧ ∀ c ∈ Icc c₀ c₁, G 0 c = ∑ i, waveC κ (σ i) (σc i) (χ i) (χc i) 0 c := by
  have tc : Continuous fun p : ℝ × ℝ => total κ (hold T c₀ c₁ e) (hold T c₀ c₁ h) p.1 p.2 := ((continuous_const.mul (hold_cont T0 c01 f.c_e)).smul continuous_const).add (hold_cont T0 c01 f.c_h)
  have Vc : Continuous fun p : ℝ × ℝ => pull κ (hold T c₀ c₁ e) (hold T c₀ c₁ h) p.1 p.2 := (continuous_const.sub tc).const_smul (κ : ℂ)
  have p := fun i => plain_held (o i) T0 c01
  have fc : Continuous fun s => ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c₀ := continuous_finset_sum _ fun i _ => by
    have := ((p i).wave κ).comp (Continuous.prodMk_left c₀)
    exact this
  have vc : Continuous fun c => ∑ i, waveC κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (σc i)) (hold T c₀ c₁ (χ i)) (hold T c₀ c₁ (χc i)) 0 c := continuous_finset_sum _ fun i _ => by
    have := ((p i).waveC κ).comp (Continuous.prodMk_right 0)
    exact this
  obtain ⟨Ψ, G, w⟩ := Twoedges.there_is Vc c₀ fc vc
  refine ⟨Ψ, G, timeless_held.mp ⟨w.whole, w.slope, fun s _ c _ => w.along s c, fun s _ c _ => w.inward s c⟩, fun s hs => ?_, fun c hc => ?_⟩
  · rw [w.first]
    exact Finset.sum_congr rfl fun i _ => wave_held κ hs (left_mem_Icc.mpr c01)
  · rw [w.second]
    exact Finset.sum_congr rfl fun i _ => waveC_held κ (left_mem_Icc.mpr T0) hc

/-- **The state is the sum of its stories.** On the two near edges let the state be a sum of quick waves with amplitudes that change slowly, up to an error `ε`. Then on the whole rectangle it is the sum of the waves of the stories that begin there. The mean square of the error is at most `C (ε ^ 2 + 1 / κ ^ 2)`, and `C` depends on the stories and on the energy, and not on `κ`, on `ε` or on the solution `Ψ`. -/
theorem mixture (T0 : 0 < T) (c01 : c₀ ≤ c₁) (δ0 : 0 < δ) (f : Filling e e' h h' T c₀ c₁ δ) (o : ∀ i, Ride e h T c₀ c₁ (σ i) (σs i) (σc i) (σsc i) (χ i) (χs i) (χc i) (χsc i)) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G → ∀ ε : ℝ,
      ∫ s in (0 : ℝ)..T, ‖Ψ s c₀ - ∑ i, wave κ (σ i) (χ i) s c₀‖ ^ 2 ≤ ε ^ 2 → ∫ c in c₀..c₁, ‖G 0 c - ∑ i, waveC κ (σ i) (σc i) (χ i) (χc i) 0 c‖ ^ 2 ≤ κ ^ 2 * ε ^ 2 →
      ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - ∑ i, wave κ (σ i) (χ i) s c‖ ^ 2 ≤ C * (ε ^ 2 + 1 / κ ^ 2) := by
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, M', E, E', M0, m, hE⟩ := f.held T0.le c01
  choose N hN using fun i => k.exists_bound_of_continuousOn (o i).c_χsc
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have l : c₀ ∈ Icc c₀ c₁ := left_mem_Icc.mpr c01
  refine ⟨|worst T c₀ c₁ δ M M' E E' (∑ i, N i)|, 1 + 2 * M / δ, abs_nonneg _, le_add_of_nonneg_right (by positivity), fun κ hκ Ψ G so ε edge start => ?_⟩
  have κ1 : 1 ≤ κ := (le_add_of_nonneg_right (by positivity)).trans hκ
  have big : 2 * M ≤ κ * δ := by
    have : 2 * M / δ ≤ κ := by linarith
    rwa [div_le_iff₀ δ0] at this
  have n := Nearly.sum fun i => nearly (N := N i) κ ((o i).held T0.le c01) (plain_held (o i) T0.le c01) m fun s hs c hc => by rw [hold_eq hs hc]; exact hN i (s, c) ⟨hs, hc⟩
  have r : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c = ∑ i, wave κ (σ i) (χ i) s c := fun s hs c hc => Finset.sum_congr rfl fun i _ => wave_held κ hs hc
  have r' : ∀ c ∈ Icc c₀ c₁, ∑ i, waveC κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (σc i)) (hold T c₀ c₁ (χ i)) (hold T c₀ c₁ (χc i)) 0 c = ∑ i, waveC κ (σ i) (σc i) (χ i) (χc i) 0 c := fun c hc => Finset.sum_congr rfl fun i _ => waveC_held κ l₀ hc
  have g := close (ε := ε) T0 c01 κ1 δ0 big m hE n (timeless_held.mpr so)
    (by
      refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s hs => ?_)) edge
      rw [uIcc_of_le T0.le] at hs
      simp only [r s hs c₀ l])
    (by
      refine le_trans (le_of_eq (intervalIntegral.integral_congr fun c hc => ?_)) start
      rw [uIcc_of_le c01] at hc
      simp only [r' c hc])
  refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_)) (g.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  rw [uIcc_of_le T0.le] at hs
  rw [uIcc_of_le c01] at hc
  simp only [r s hs c hc]

/-- **Finitely many stories with different momenta.** `σc i s c` is the momentum that belongs to `c` in the story `i`, as a part of `κ`. At each pair of sizes no two stories have the same one. -/
structure Family (e : ℝ → ℝ → ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ : ℝ) (σ σs σc σsc σcc : ι → ℝ → ℝ → ℝ) (χ χs χc χsc : ι → ℝ → ℝ → W) : Prop where
  ride : ∀ i, Ride e h T c₀ c₁ (σ i) (σs i) (σc i) (σsc i) (χ i) (χs i) (χc i) (χsc i)
  c_σcc : ∀ i, ContinuousOn (fun p : ℝ × ℝ => σcc i p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  σ_cc : ∀ i, ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (σc i s) (σcc i s c) c
  differ : ∀ i j, i ≠ j → ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, σc i s c ≠ σc j s c

end mixture

#print axioms energy_edges
#print axioms Nearly.sum
#print axioms nearly
#print axioms high
#print axioms close
#print axioms Filling.held
#print axioms plain_held
#print axioms wave_held
#print axioms waveC_held
#print axioms timeless_held
#print axioms there_is
#print axioms mixture
end Mixedholes
