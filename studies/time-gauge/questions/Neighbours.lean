import Uneven
import Climb

/- Places that act on each other. The motions for two choices of clock rates need not commute, and nothing is said about what they do to each other. A move of space carries the rates along, and the energy for a sum of rates is the sum of the energies. -/
namespace Neighbours
open Typical Bare Beats Generate Solved Filter Stretched Charts Set Uneven
open scoped InnerProductSpace Topology ContDiff NNReal

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X] {n : WithTop ℕ∞} {P : Set (OpenPartialHomeomorph X E)}

/-- Clocks that all run forward, at rates that depend smoothly on the place. -/
def Rates (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (N : X → ℝ) : Prop := Smooth P n N ∧ ∀ p, 0 < N p

/-- The rates `N` vary at the place `p`. -/
def Varies (P : Set (OpenPartialHomeomorph X E)) (N : X → ℝ) (p : X) : Prop := ∃ c ∈ P, p ∈ c.source ∧ fderiv ℝ (fun y => N (c.symm y)) (c p) ≠ 0

/-- **A universe whose places may act on each other in any way.** For all clock rates `N` that are smooth and run forward there is a motion `V N`, with an energy `H N` on a common set `D` of states that the motions do not leave. The energies are sums over the places: the energy for the rates `f + r g` is that for `f` and `r` times that for `g`.
    For all smooth moves of space there are symmetries `U φ` that carry the rates along, and a smooth path of moves that starts with no move starts with no change of the states. Whether motions for different rates commute, and what comes out if they do not, is left open. -/
structure Theory (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (V : (X → ℝ) → ℝ → J →ₗᵢ[ℂ] J) (U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J) (D : Submodule ℂ J) (H : (X → ℝ) → D →ₗ[ℂ] J) : Prop where
  atlas : Atlas P n
  motion : ∀ {N}, Rates P n N → Motion (V N)
  move : ∀ {φ N}, Move P n φ → Rates P n N → ∀ t z, U φ (V N t z) = V (N ∘ φ.symm) t (U φ z)
  undo : ∀ {φ}, Move P n φ → ∀ z, U φ.symm (U φ z) = z
  near : ∀ {φ}, Path P n φ → ∀ z, Tendsto (fun r => U (φ r) z) (𝓝 0) (𝓝 z)
  stays : ∀ {N}, Rates P n N → ∀ t (d : D), V N t (d : J) ∈ D
  energy : ∀ {N}, Rates P n N → ∀ d : D, HasDerivAt (fun t => V N t (d : J)) (-Complex.I • H N d) 0
  sum : ∀ {f g}, Smooth P n f → Smooth P n g → ∀ (r : ℝ) (d : D), H (f + r • g) d = H f d + (r : ℂ) • H g d

variable {V : (X → ℝ) → ℝ → J →ₗᵢ[ℂ] J} {U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J} {D : Submodule ℂ J} {H : (X → ℝ) → D →ₗ[ℂ] J}

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Theory.back (w : Theory P n V U D H) {φ : ℝ → X ≃ₜ X} (h : Path P n φ) (z : J) : Tendsto (fun r => U (φ r).symm z) (𝓝 0) (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (w.near h z)).congr fun r => ?_
  conv_rhs => rw [← w.undo (h.moves r) z]
  rw [← map_sub, LinearIsometry.norm_map, w.undo (h.moves r), norm_sub_rev]

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The energy moves a state on, at all times. -/
theorem Theory.flow (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (d : D) (t : ℝ) : HasDerivAt (fun t => V N t (d : J)) (-Complex.I • H N ⟨V N t (d : J), w.stays hN t d⟩) t := by
  have h := w.energy hN ⟨V N t (d : J), w.stays hN t d⟩
  rw [← sub_self t] at h
  have := HasDerivAt.scomp (h := fun s => s - t) t h ((hasDerivAt_id t).sub_const t)
  rw [one_smul] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show V N s (d : J) = V N (s - t) (V N t (d : J))
  rw [← (w.motion hN).add, sub_add_cancel]

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The energy and the motion with the same rates commute. -/
theorem Theory.same (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (d : D) (t : ℝ) : H N ⟨V N t (d : J), w.stays hN t d⟩ = V N t (H N d) := by
  have a := w.flow hN d t
  have b := deriv_at (w.motion hN).add (w.energy hN d) t
  have e := a.unique b
  rw [map_smul] at e
  exact smul_right_injective J (neg_ne_zero.mpr Complex.I_ne_zero) e

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Theory.symm (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) (d d' : D) : ⟪(d : J), H N d'⟫_ℂ = ⟪H N d, (d' : J)⟫_ℂ := by
  have a := (w.energy hN d).inner ℂ (w.energy hN d')
  have b : (fun t => ⟪V N t (d : J), V N t (d' : J)⟫_ℂ) = fun _ => ⟪(d : J), (d' : J)⟫_ℂ := funext fun t => (V N t).inner_map_map _ _
  rw [b] at a
  have := a.unique (hasDerivAt_const _ _)
  rw [(w.motion hN).none, (w.motion hN).none, inner_smul_left, inner_smul_right] at this
  simp only [map_neg, Complex.conj_I, neg_neg, neg_mul] at this
  have := mul_left_cancel₀ Complex.I_ne_zero (neg_add_eq_zero.mp this)
  exact this

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Rates with something added that is not negative. -/
theorem Rates.more {N g : X → ℝ} (hN : Rates P n N) (hg : Smooth P n g) (g0 : ∀ p, 0 ≤ g p) {r : ℝ} (r0 : 0 ≤ r) : Rates P n (N + r • g) :=
  ⟨smooth_add hN.1 (smooth_smul hg r), fun p => add_pos_of_pos_of_nonneg (hN.2 p) (mul_nonneg r0 (g0 p))⟩

/-- **Balance.** Take any universe whose places act on each other in any way, with energies of any sign, and clock rates `N` that vary at the place `p`. If a state stands still under these clocks, with any sharp energy `e`, then its mean energy at the place `p` is exactly zero.
    So a state can stand still under clocks that do not agree only if what has positive energy and what has negative energy balance at every single place where the rates vary. -/
theorem balance (w : Theory P n V U D H) (one : 1 ≤ n) {N : X → ℝ} (hN : Rates P n N) {c : OpenPartialHomeomorph X E} (hc : c ∈ P) {p : X} (hp : p ∈ c.source) (slope : fderiv ℝ (fun y => N (c.symm y)) (c p) ≠ 0) :
    ∃ W ∈ 𝓝 p, ∀ (x : D) (e : ℝ), H N x = (e : ℂ) • (x : J) → ∀ g, Smooth P n g → (∀ q, 0 ≤ g q) → tsupport g ⊆ W → ⟪(x : J), H g x⟫_ℂ = 0 := by
  obtain ⟨W, hW, sl⟩ := slides_at w.atlas one hN.1 hc hp slope
  refine ⟨W, hW, fun x e hx g hg g0 gW => ?_⟩
  obtain ⟨φ, path, hφ⟩ := sl g hg gW
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⟪H g x, U (φ r).symm (x : J)⟫_ℂ = 0 := by
    filter_upwards [hφ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr r0
    have r0 : 0 < r := r0
    have hM := hN.more hg g0 r0.le
    set M := N + r • g with hMd
    set y := U (φ r).symm (x : J) with hy
    -- The moved state stands still under the moved rates.
    have dy : HasDerivAt (fun t => V M t y) (-Complex.I • ((e : ℂ) • y)) 0 := by
      have a : HasDerivAt (fun t => U (φ r).symm (V N t (x : J))) (U (φ r).symm (-Complex.I • H N x)) 0 := ((U (φ r).symm).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (w.energy hN x)
      have b : (fun t => U (φ r).symm (V N t (x : J))) = fun t => V M t y := funext fun t => by
        rw [w.move ⟨(path.moves r).2, (path.moves r).1⟩ hN, Homeomorph.symm_symm, hr]
      rw [b, map_smul, hx, map_smul] at a
      exact a
    have a := (w.energy hM x).inner ℂ dy
    have b : (fun t => ⟪V M t (x : J), V M t y⟫_ℂ) = fun _ => ⟪(x : J), y⟫_ℂ := funext fun t => (V M t).inner_map_map _ _
    rw [b] at a
    have q := a.unique (hasDerivAt_const _ _)
    rw [(w.motion hM).none, (w.motion hM).none, w.sum hN.1 hg, hx, inner_smul_left, inner_smul_right, inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal] at q
    simp only [map_neg, Complex.conj_I, neg_neg] at q
    have : Complex.I * ((r : ℂ) * ⟪H g x, y⟫_ℂ) = 0 := by linear_combination q
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left Complex.I_ne_zero)).resolve_left (by exact_mod_cast r0.ne'))
  have lim : Tendsto (fun r => ⟪H g x, U (φ r).symm (x : J)⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪H g x, (x : J)⟫_ℂ) := (tendsto_const_nhds.inner (w.back path x)).mono_left nhdsWithin_le_nhds
  have z : ⟪H g x, (x : J)⟫_ℂ = 0 := tendsto_nhds_unique (lim.congr' ev) tendsto_const_nhds
  rw [← inner_conj_symm, z, map_zero]

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem smooth_cont (a : Atlas P n) {f : X → ℝ} (hf : Smooth P n f) : Continuous f := continuous_iff_continuousAt.mpr fun p => by
  obtain ⟨c, hc, s⟩ := a.cover p
  have h : ContinuousAt (fun q => f (c.symm (c q))) p := ContinuousAt.comp (g := fun y => f (c.symm y)) (hf c hc _ (c.map_source s)).continuousAt (c.continuousAt s)
  refine h.congr ?_
  filter_upwards [c.open_source.mem_nhds s] with q hq
  rw [c.left_inv hq]

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- On a closed space some part of `g` fits below the rates everywhere. -/
theorem below [CompactSpace X] [Nonempty X] (a : Atlas P n) {N g : X → ℝ} (hN : Rates P n N) (hg : Smooth P n g) (g0 : ∀ p, 0 ≤ g p) : ∃ η > 0, ∀ p, η * g p ≤ N p := by
  have d : ∀ p, 0 < 1 + g p := fun p => by linarith [g0 p]
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty (f := fun p => N p / (1 + g p)) (((smooth_cont a hN.1).div (continuous_const.add (smooth_cont a hg)) fun p => (d p).ne').continuousOn)
  refine ⟨N q / (1 + g q), div_pos (hN.2 q) (d q), fun p => ?_⟩
  have := (le_div_iff₀ (d p)).mp (hq (mem_univ p))
  have h0 := div_pos (hN.2 q) (d q)
  nlinarith

/-- The energy is nowhere negative: no rates that are nowhere negative give a negative mean energy. -/
def Upright (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (D : Submodule ℂ J) (H : (X → ℝ) → D →ₗ[ℂ] J) : Prop := ∀ g, Smooth P n g → (∀ p, 0 ≤ g p) → ∀ d : D, 0 ≤ (⟪(d : J), H g d⟫_ℂ).re

/-- **With energy that is nowhere negative, nothing comes back where the clocks disagree.** Take a closed universe whose places act on each other in any way, and clock rates that run forward and vary at the place `p`. Let the energy be nowhere negative.
    Then a state that comes back along any times whatever, however rare they are, has no energy at the place `p`. -/
theorem nothing [CompactSpace X] (w : Theory P n V U D H) (up : Upright P n D H) (one : 1 ≤ n) {N : X → ℝ} (hN : Rates P n N) {c : OpenPartialHomeomorph X E} (hc : c ∈ P) {p : X} (hp : p ∈ c.source) (slope : fderiv ℝ (fun y => N (c.symm y)) (c p) ≠ 0) :
    ∃ W ∈ 𝓝 p, ∀ (s : ℕ → ℝ), Tendsto (fun n => |s n|) atTop atTop → ∀ x : D, (x : J) ∈ AllOrNone.Along (V N) s → ∀ g, Smooth P n g → (∀ q, 0 ≤ g q) → tsupport g ⊆ W → (⟪(x : J), H g x⟫_ℂ).re = 0 := by
  obtain ⟨W, hW, sl⟩ := slides_at w.atlas one hN.1 hc hp slope
  refine ⟨W, hW, fun s inf x back g hg g0 gW => ?_⟩
  haveI : Nonempty X := ⟨p⟩
  have back : Tendsto (fun n => V N (s n) (x : J)) atTop (𝓝 x) := back
  obtain ⟨φ, path, hφ⟩ := sl g hg gW
  obtain ⟨η, η0, hη⟩ := below w.atlas hN hg g0
  have rate : ∀ r : ℝ, 0 ≤ r → Rates P n (N + r • g) := fun r r0 => hN.more hg g0 r0
  have mN := w.motion hN
  by_contra ne
  have c0 : 0 < (⟪(x : J), H g x⟫_ℂ).re := lt_of_le_of_ne (up g hg g0 x) (Ne.symm ne)
  -- The energy of `g` may be used as the energy that tells the motions apart.
  have pos : Climb.Positive (H g) := ⟨fun d d' => by
    have h1 := w.symm (rate 1 zero_le_one) d d'
    rw [w.sum hN.1 hg, w.sum hN.1 hg, Complex.ofReal_one, one_smul, one_smul, inner_add_right, inner_add_left, w.symm hN] at h1
    exact add_left_cancel h1, up g hg g0⟩
  obtain ⟨ε, ε0, small⟩ : ∃ ε > 0, 4 * (ε * ‖H g x‖) ≤ (⟪(x : J), H g x⟫_ℂ).re := by
    refine ⟨(⟪(x : J), H g x⟫_ℂ).re / (4 * (‖H g x‖ + 1)), by positivity, ?_⟩
    have : 0 ≤ ‖H g x‖ := norm_nonneg _
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  -- Small slides, and short times, change `x` little.
  have near : ∀ᶠ r in 𝓝 (0 : ℝ), ‖U (φ r).symm (x : J) - x‖ < ε / 8 := (tendsto_iff_norm_sub_tendsto_zero.mp (w.back path x)).eventually_lt_const (by linarith)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp (hφ.and near)
  obtain ⟨τ, τ0, hτ⟩ := Metric.eventually_nhds_iff.mp ((tendsto_iff_norm_sub_tendsto_zero.mp (mN.start (x : J))).eventually_lt_const (show 0 < ε / 8 by linarith))
  have inD : ∀ r ∈ Icc 0 (δ / 2), N ∘ φ r = N + r • g ∧ ‖U (φ r).symm (x : J) - x‖ < ε / 8 := fun r hr => hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2])
  classical
  let u : ℝ → ℝ → D := fun r t => if h : 0 ≤ r then ⟨V (N + r • g) (-t) (x : J), w.stays (rate r h) _ x⟩ else x
  have hu : ∀ r (h : 0 ≤ r) t, u r t = ⟨V (N + r • g) (-t) (x : J), w.stays (rate r h) _ x⟩ := fun r h t => dif_pos h
  -- The mean energy of a moved state stays below one bound.
  have energy : ∀ r, 0 ≤ r → ∀ t, (⟪(u r t : J), H g (u r t)⟫_ℂ).re ≤ ((⟪(x : J), H N x⟫_ℂ).re + r * (⟪(x : J), H g x⟫_ℂ).re) / η := fun r h t => by
    have e1 : ⟪(u r t : J), H (N + r • g) (u r t)⟫_ℂ = ⟪(x : J), H (N + r • g) x⟫_ℂ := by
      rw [hu r h, w.same (rate r h)]; exact (V _ _).inner_map_map _ _
    rw [w.sum hN.1 hg, w.sum hN.1 hg, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at e1
    have e1 := congrArg Complex.re e1
    rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at e1
    have e2 := up (N + (-η) • g) (smooth_add hN.1 (smooth_smul hg _)) (fun q => by show 0 ≤ N q + -η * g q; linarith [hη q]) (u r t)
    rw [w.sum hN.1 hg, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul] at e2
    have e3 := mul_nonneg h (up g hg g0 (u r t))
    rw [le_div_iff₀ η0]; linarith
  refine ne (Climb.apart (u := u) (C := ((⟪(x : J), H N x⟫_ℂ).re + δ / 2 * (⟪(x : J), H g x⟫_ℂ).re) / η) (a := ‖(x : J)‖) pos (half_pos δ0) (fun r hr t => ?_) (fun r hr r' hr' t => ?_) (fun r hr t => ?_) (half_pos τ0) small fun T => ?_)
  · rw [hu r hr.1]; exact ((V _ _).norm_map _).le
  · have d : ∀ r, 0 ≤ r → HasDerivAt (fun t => (u r t : J)) (Complex.I • H (N + r • g) (u r t)) t := fun r h => by
      have := HasDerivAt.scomp (h := fun t : ℝ => -t) t (w.flow (rate r h) x (-t)) (hasDerivAt_neg t)
      rw [neg_smul, neg_smul, one_smul, neg_neg] at this
      have e : (fun t => (u r t : J)) = (fun t => V (N + r • g) t (x : J)) ∘ fun t : ℝ => -t := funext fun t => by rw [hu r h]; rfl
      rw [e, hu r h]; exact this
    have := (d r hr.1).inner ℂ (d r' hr'.1)
    refine this.congr_deriv ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_I, ← w.symm (rate r hr.1), w.sum hN.1 hg, w.sum hN.1 hg, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  · refine (energy r hr.1 t).trans ?_
    have := up g hg g0 x
    have := hr.2
    gcongr
  · -- The late times at which all of them are close to `x`.
    have close : ∀ᶠ n in atTop, ‖V N (s n) (x : J) - x‖ < ε / 8 := (tendsto_iff_norm_sub_tendsto_zero.mp back).eventually_lt_const (by linarith)
    obtain ⟨m, hm, big⟩ := (close.and (inf.eventually_ge_atTop T)).exists
    refine ⟨|s m|, big, fun t ht r hr => ?_⟩
    obtain ⟨sh, sm⟩ := inD r hr
    have e : V (N + r • g) (-t) (U (φ r).symm (x : J)) = U (φ r).symm (V N (-t) (x : J)) := by
      rw [w.move ⟨(path.moves r).2, (path.moves r).1⟩ hN, Homeomorph.symm_symm, sh]
    have f : ‖V N (-t) (x : J) - x‖ < ε / 4 := by
      have h1 : ‖V N (-t) (x : J) - x‖ = ‖V N t (x : J) - x‖ := by rw [← mN.mirror (-t), abs_neg, mN.mirror]
      have h2 : V N t (x : J) - x = V N (t - |s m|) (V N |s m| (x : J) - x) + (V N (t - |s m|) (x : J) - x) := by
        rw [map_sub, ← mN.add, sub_add_cancel]; abel
      have h3 : ‖V N (t - |s m|) (x : J) - x‖ < ε / 8 := hτ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
      rw [h1, h2]
      refine (norm_add_le _ _).trans_lt ?_
      rw [LinearIsometry.norm_map, mN.mirror]; linarith
    rw [hu r hr.1]
    have g1 : V (N + r • g) (-t) (x : J) - x = V (N + r • g) (-t) (x - U (φ r).symm (x : J)) + U (φ r).symm (V N (-t) (x : J) - x) + (U (φ r).symm (x : J) - x) := by
      rw [map_sub, e, map_sub]; abel
    show ‖V (N + r • g) (-t) (x : J) - x‖ ≤ ε
    rw [g1]
    refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map, norm_sub_rev]; linarith

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Theory.world (w : Theory P n V U D H) {N : X → ℝ} (hN : Rates P n N) {ψ : D →ₗ[ℂ] ℂ} (inv : ∀ t (d : D), ψ ⟨V N t (d : J), w.stays hN t d⟩ = ψ d) :
    World (V N) D.subtypeₗᵢ (fun t d => ⟨V N t (d : J), w.stays hN t d⟩) (H N) ψ :=
  { none := (w.motion hN).none, add := (w.motion hN).add, cont := (w.motion hN).cont, energy := fun d => w.energy hN d, stays := fun _ _ => rfl, still := fun t d => inv t d }

/-- **Time for ever where clocks disagree and there is energy.** In a closed universe whose places act on each other in any way and whose energy is nowhere negative, let the clocks run forward, and let there be energy at a place where their rates vary.
    Then, in every state of the universe that the motion with these rates does not change, almost all questions tell time and law, for ever, and they tell one time. -/
theorem clocks [CompactSpace X] (w : Theory P n V U D H) (up : Upright P n D H) (one : 1 ≤ n) {N : X → ℝ} (hN : Rates P n N) {c : OpenPartialHomeomorph X E} (hc : c ∈ P) {p : X} (hp : p ∈ c.source) (slope : fderiv ℝ (fun y => N (c.symm y)) (c p) ≠ 0)
    (there : ∀ W ∈ 𝓝 p, ∃ g, Smooth P n g ∧ (∀ q, 0 ≤ g q) ∧ tsupport g ⊆ W ∧ ∃ d : D, (⟪(d : J), H g d⟫_ℂ).re ≠ 0)
    (dense : Dense (D : Set J)) {ψ : D →ₗ[ℂ] ℂ} (proper : Decided.State ψ) (inv : ∀ t (d : D), ψ ⟨V N t (d : J), w.stays hN t d⟩ = ψ d) {S : Type} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells (V N) D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (V N) D.subtypeₗᵢ (q s) (q s')} := by
  obtain ⟨W, hW, e⟩ := nothing w up one hN hc hp slope
  obtain ⟨g, hg, g0, gW, x, hx⟩ := there W hW
  have dr : DenseRange D.subtypeₗᵢ := by
    show Dense (Set.range fun d : D => (d : J))
    rw [show Set.range (fun d : D => (d : J)) = (D : Set J) from Subtype.range_coe]; exact dense
  exact Chance.many (w.world hN inv) dr proper (x := x) (fun s inf back => hx (e s inf x back g hg g0 gW)) k

#print axioms balance
#print axioms nothing
#print axioms clocks
end Neighbours
