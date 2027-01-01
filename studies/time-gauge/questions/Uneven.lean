import Stretched
import Slides
import Bump
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

/- Clocks that do not all run at one rate. Moving space a little changes the rates a little. A state that comes back under both choices of rates comes back under their difference too, and this difference adds up over a long time. -/
namespace Uneven
open Typical Bare Beats Generate Solved Filter Stretched
open scoped InnerProductSpace Topology ContDiff NNReal

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {A B : ℝ → J →ₗᵢ[ℂ] J}

/-- **Moves that shear a motion.** The motion `U r`, close to no motion at all when `r` is small, turns the motion `A` into `A` together with `B` at the rate `r`. -/
structure Shears (U A B : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  shear : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t x, U r (A t x) = A t (B (r * t) (U r x))
  near : ∀ x, Tendsto (fun r => U r x) (𝓝[>] 0) (𝓝 x)

/-- **What comes back is untouched by the shear.** If a state comes back along some times under the motion `A`, however late these times are, then the motion `B` does not change it at all.
    Nothing is said about the energies: they may have any sign, and `A` may have as many states with a sharp energy as one likes. -/
theorem untouched {U : ℝ → J →ₗᵢ[ℂ] J} (h : Shears U A B) (m : Motion B) {s : ℕ → ℝ} (inf : Tendsto (fun n => |s n|) atTop atTop) {x : J} (back : x ∈ AllOrNone.Along A s) (u : ℝ) : B u x = x := by
  have back : Tendsto (fun n => A (s n) x) atTop (𝓝 x) := back
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε ε0 => ?_))
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖U r x - x‖ < ε / 4 := (tendsto_iff_norm_sub_tendsto_zero.mp (h.near x)).eventually_lt_const (by linarith)
  obtain ⟨δ, δ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.shear.and small)
  have δ0 : 0 < δ := δ0
  have close : ∀ᶠ n in atTop, ‖A (s n) x - x‖ < ε / 4 := (tendsto_iff_norm_sub_tendsto_zero.mp back).eventually_lt_const (by linarith)
  obtain ⟨n, hn, big⟩ := (close.and (inf.eventually_gt_atTop (|u| / δ))).exists
  have s0 : 0 < |s n| := lt_of_le_of_lt (by positivity) big
  rcases eq_or_ne u 0 with z | u0
  · rw [z, m.none, sub_self, norm_zero, zero_add]; exact ε0.le
  -- The move `r` that adds up to `u` in the time `s n`.
  have ur : 0 < |u| / |s n| ∧ |u| / |s n| < δ := ⟨by positivity, by rwa [div_lt_iff₀ s0, mul_comm, ← div_lt_iff₀ δ0]⟩
  obtain ⟨sh, sm⟩ := hδ ur
  set r := |u| / |s n| with hr
  have same : |r * s n| = |u| := by rw [abs_mul, abs_of_pos ur.1, hr, div_mul_cancel₀ _ s0.ne']
  have e : ‖B u x - x‖ = ‖B (r * s n) x - x‖ := by rw [← m.mirror u, ← m.mirror (r * s n), same]
  have t1 : ‖A (s n) (B (r * s n) (x - U r x))‖ < ε / 4 := by rw [LinearIsometry.norm_map, LinearIsometry.norm_map, norm_sub_rev]; exact sm
  have t2 : ‖U r (A (s n) x - x)‖ < ε / 4 := by rw [LinearIsometry.norm_map]; exact hn
  have t3 : ‖A (s n) x - x‖ < ε / 4 := hn
  have d : A (s n) (B (r * s n) x - x) = A (s n) (B (r * s n) (x - U r x)) + U r (A (s n) x - x) + (U r x - x) - (A (s n) x - x) := by
    rw [map_sub (B (r * s n)), map_sub (A (s n)), map_sub (A (s n)), ← sh, map_sub]; abel
  rw [e, zero_add, ← (A (s n)).norm_map, d]
  refine (norm_sub_le _ _).trans ?_
  have := (norm_add_le (A (s n) (B (r * s n) (x - U r x)) + U r (A (s n) x - x)) (U r x - x)).trans (add_le_add_right (norm_add_le _ _) _)
  linarith

section space
open Charts Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X] {n : WithTop ℕ∞} {P : Set (OpenPartialHomeomorph X E)}

/-- **The constraints of a universe whose places do not act on each other.** For every smooth choice `N` of clock rates over the space `X` there is a motion `V N`, for all smooth moves of space there are symmetries `U φ`, and:
    the motions for two choices of rates add up; they have no jumps; a move of space carries the rates along; and a smooth path of moves that starts with no move starts with no change of the states.
    Nothing is said about what is at the places, about the energies, or about the shape of the space. -/
structure Constraints (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (V : (X → ℝ) → J →ₗᵢ[ℂ] J) (U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J) : Prop where
  atlas : Atlas P n
  add : ∀ {f g}, Smooth P n f → Smooth P n g → ∀ z, V (f + g) z = V f (V g z)
  cont : ∀ {f}, Smooth P n f → ∀ z, Continuous fun t : ℝ => V (t • f) z
  move : ∀ {φ f}, Move P n φ → Smooth P n f → ∀ z, U φ (V f z) = V (f ∘ φ.symm) (U φ z)
  undo : ∀ {φ}, Move P n φ → ∀ z, U φ.symm (U φ z) = z
  near : ∀ {φ}, Path P n φ → ∀ z, Tendsto (fun r => U (φ r) z) (𝓝 0) (𝓝 z)

/-- The motion with the clock rates `N`. -/
def run (V : (X → ℝ) → J →ₗᵢ[ℂ] J) (N : X → ℝ) (t : ℝ) : J →ₗᵢ[ℂ] J := V (t • N)

variable {V : (X → ℝ) → J →ₗᵢ[ℂ] J} {U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J}

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem smooth_smul {f : X → ℝ} (h : Smooth P n f) (t : ℝ) : Smooth P n (t • f) := fun c hc y hy => contDiffAt_const.mul (h c hc y hy)

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem smooth_add {f g : X → ℝ} (h : Smooth P n f) (h' : Smooth P n g) : Smooth P n (f + g) := fun c hc y hy => (h c hc y hy).add (h' c hc y hy)

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem smooth_mul {f g : X → ℝ} (h : Smooth P n f) (h' : Smooth P n g) : Smooth P n (f * g) := fun c hc y hy => (h c hc y hy).mul (h' c hc y hy)

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Constraints.motion (w : Constraints P n V U) {N : X → ℝ} (hN : Smooth P n N) : Motion (run V N) := by
  have add : ∀ s t x, run V N (s + t) x = run V N s (run V N t x) := fun s t x => by
    show V ((s + t) • N) x = _
    rw [add_smul]; exact w.add (smooth_smul hN s) (smooth_smul hN t) x
  refine ⟨fun x => (run V N 0).injective ?_, add, fun x => w.cont hN x⟩
  rw [← add, add_zero]

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Constraints.back (w : Constraints P n V U) {φ : ℝ → X ≃ₜ X} (h : Path P n φ) (z : J) : Tendsto (fun r => U (φ r).symm z) (𝓝 0) (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (w.near h z)).congr fun r => ?_
  conv_rhs => rw [← w.undo (h.moves r) z]
  rw [← map_sub, LinearIsometry.norm_map, w.undo (h.moves r), norm_sub_rev]

/-- The place `p` has no part in the constraints, as far as the state `z` goes: no choice of rates near `p` changes it. -/
def Empty (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (V : (X → ℝ) → J →ₗᵢ[ℂ] J) (W : Set X) (z : J) : Prop := ∀ g, Smooth P n g → tsupport g ⊆ W → V g z = z

/-- **The slides at a place where the rates vary.** The place has a surrounding `W`, depending only on the rates, such that every smooth `g` that is zero outside `W` is what small slides of space add to the rates: exactly `r g` for the slide by the amount `r`. -/
theorem slides_at (a : Atlas P n) (one : 1 ≤ n) {N : X → ℝ} (hN : Smooth P n N) {c : OpenPartialHomeomorph X E} (hc : c ∈ P) {p : X} (hp : p ∈ c.source) (slope : fderiv ℝ (fun y => N (c.symm y)) (c p) ≠ 0) :
    ∃ W ∈ 𝓝 p, ∀ g, Smooth P n g → tsupport g ⊆ W → ∃ φ : ℝ → X ≃ₜ X, Path P n φ ∧ ∀ᶠ r in 𝓝 (0 : ℝ), N ∘ φ r = N + r • g := by
  obtain ⟨Φ, ℓ, v, pΦ, ΦO, hv, s1, s2, e⟩ := straight one c.open_target (hN c hc) (c.map_source hp) slope
  let d := c.trans Φ
  have sd : ∀ q, q ∈ d.source ↔ q ∈ c.source ∧ c q ∈ Φ.source := fun q => by rw [OpenPartialHomeomorph.trans_source]; rfl
  have td : ∀ y, y ∈ d.target ↔ y ∈ Φ.target ∧ Φ.symm y ∈ c.target := fun y => by rw [OpenPartialHomeomorph.trans_target]; rfl
  have fd : Fits P n d := fun b hb => by
    refine ⟨fun y hy hs => ?_, fun y hy hs => ?_⟩
    · obtain ⟨h1, h2⟩ := (td y).mp hy
      exact ContDiffAt.comp y (g := fun y => b (c.symm y)) (f := Φ.symm) (a.agree c hc b hb _ h2 hs) (s2 y h1)
    · obtain ⟨h1, h2⟩ := (sd _).mp hs
      exact ContDiffAt.comp y (g := Φ) (f := fun y => c (b.symm y)) (s1 _ h2) (a.agree b hb c hc y hy h1)
  have Nd : ∀ q ∈ d.source, ℓ (d q) = N q := fun q hq => by
    obtain ⟨h1, h2⟩ := (sd q).mp hq
    show ℓ (Φ (c q)) = N q
    rw [e _ h2, c.left_inv h1]
  have pd : p ∈ d.source := (sd p).mpr ⟨hp, pΦ⟩
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (d.open_target.mem_nhds (d.map_source pd))
  let K := Metric.closedBall (d p) ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨d.symm '' Metric.ball (d p) ρ, ?_, fun g hg gW => ?_⟩
  · have := d.symm.image_mem_nhds (d.map_source pd) (Metric.ball_mem_nhds _ ρ0)
    rwa [d.left_inv pd] at this
  have g0 : ∀ q ∉ d.symm '' K, g q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport fun t => hq (image_mono Metric.ball_subset_closedBall (gW t))
  have us := lower_smooth a fd hg g0 hK hρ
  have u0 : ∀ y ∉ K, lower d g y = 0 := fun y hy => lower_off g0 hρ hy
  obtain ⟨L, hL⟩ := (us.of_le one).lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro hK fun y hy => u0 y hy) le_rfl
  obtain ⟨φ, path, hφ⟩ := Slides.slides one a fd us hK hρ u0 hL hv Nd
  refine ⟨φ, path, ?_⟩
  filter_upwards [hφ] with r hr
  funext q
  show N (φ r q) = N q + r * g q
  rw [hr, lift_lower g0 hρ]

/-- **A state that comes back is empty wherever the clock rates vary.** Let the rates `N` vary at the place `p`. Then `p` has a surrounding `W`, which depends only on the rates and the place, such that no state that comes back along any times whatever is changed by rates that differ from zero only in `W`. -/
theorem empty (w : Constraints P n V U) (one : 1 ≤ n) {N : X → ℝ} (hN : Smooth P n N) {c : OpenPartialHomeomorph X E} (hc : c ∈ P) {p : X} (hp : p ∈ c.source) (slope : fderiv ℝ (fun y => N (c.symm y)) (c p) ≠ 0) :
    ∃ W ∈ 𝓝 p, ∀ (s : ℕ → ℝ), Tendsto (fun n => |s n|) atTop atTop → ∀ z ∈ AllOrNone.Along (run V N) s, Empty P n V W z := by
  obtain ⟨W, hW, sl⟩ := slides_at w.atlas one hN hc hp slope
  refine ⟨W, hW, fun s inf z hz g hg gW => ?_⟩
  obtain ⟨φ, path, hφ⟩ := sl g hg gW
  have shears : Shears (fun r => U (φ r).symm) (run V N) (run V g) := by
    refine ⟨?_, fun x => (w.back path x).mono_left nhdsWithin_le_nhds⟩
    filter_upwards [hφ.filter_mono nhdsWithin_le_nhds] with r hr t x
    have e : (t • N) ∘ (φ r) = t • N + (r * t) • g := funext fun q => by
      have h : N (φ r q) = N q + r * g q := congrFun hr q
      show t * N (φ r q) = t * N q + r * t * g q
      rw [h]; ring
    show U (φ r).symm (V (t • N) x) = V (t • N) (V ((r * t) • g) (U (φ r).symm x))
    rw [w.move ⟨(path.moves r).2, (path.moves r).1⟩ (smooth_smul hN t), ← w.add (smooth_smul hN t) (smooth_smul hg _), ← e]; rfl
  have := untouched shears (w.motion hg) inf hz 1
  rwa [show run V g 1 = V g by unfold run; rw [one_smul]] at this

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem smooth_comp (a : Atlas P n) {f : X → ℝ} (hf : Smooth P n f) {φ : X ≃ₜ X} (h : Maps P n φ) : Smooth P n (f ∘ φ) := fun c hc y hy => by
  obtain ⟨d, hd, s⟩ := a.cover (φ (c.symm y))
  have e : (fun y => (f ∘ φ) (c.symm y)) =ᶠ[𝓝 y] fun y => f (d.symm (d (φ (c.symm y)))) := by
    filter_upwards [(φ.continuous.continuousAt.comp (c.continuousAt_symm hy)).preimage_mem_nhds (d.open_source.mem_nhds s)] with q hq
    show f (φ (c.symm q)) = f (d.symm (d (φ (c.symm q))))
    rw [d.left_inv (show φ (c.symm q) ∈ d.source from hq)]
  exact (ContDiffAt.comp y (g := fun y => f (d.symm y)) (f := fun y => d (φ (c.symm y))) (hf d hd _ (d.map_source s)) (h c hc d hd y hy s)).congr_of_eventuallyEq e

/-- **If one place is empty, all places are.** Small slides of space carry the empty place anywhere, since the space hangs together. -/
theorem spread [PreconnectedSpace X] (w : Constraints P n V U) (one : 1 ≤ n) (fin : n ≤ ∞) {p : X} {W : Set X} (hW : W ∈ 𝓝 p) (h : ∀ z, Empty P n V W z) (q : X) : ∃ W ∈ 𝓝 q, ∀ z, Empty P n V W z := by
  let Z : Set X := {q | ∃ W ∈ 𝓝 q, ∀ z, Empty P n V W z}
  have op : IsOpen Z := isOpen_iff_mem_nhds.mpr fun q ⟨W, hW, h⟩ => by
    filter_upwards [eventually_mem_nhds_iff.mpr hW] with q' hq' using ⟨W, hq', h⟩
  have cl : IsClosed Z := isClosed_of_closure_subset fun q hq => by
    obtain ⟨c, hc, s⟩ := w.atlas.cover q
    obtain ⟨u, K, hu, hK, KT, u0, u1⟩ := Bump.exists_bump (c q) (c.open_target.mem_nhds (c.map_source s))
    have us : ContDiff ℝ n u := (hu ⊤).of_le fin
    obtain ⟨L, hL⟩ := (us.of_le one).lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro hK fun y hy => u0 y hy) le_rfl
    have sm : ∀ᶠ q' in 𝓝 q, L * ‖c q - c q'‖ < 1 := by
      have t : Tendsto (fun q' => (L : ℝ) * ‖c q - c q'‖) (𝓝 q) (𝓝 (L * ‖c q - c q‖)) := ((tendsto_const_nhds.sub (c.continuousAt s)).norm).const_mul _
      rw [sub_self, norm_zero, mul_zero] at t
      exact t.eventually_lt_const one_pos
    obtain ⟨q', ⟨⟨h1, h2⟩, h3⟩, W, hW, he⟩ := mem_closure_iff_nhds.mp hq _ (((c.open_source.mem_nhds s) |> inter_mem <| (c.continuousAt s).eventually u1) |> inter_mem <| sm)
    obtain ⟨φ, mφ, on, -⟩ := Slides.slide one w.atlas (w.atlas.fits hc) us hK KT u0 hL h3
    have e : φ q' = q := by
      obtain ⟨m, e⟩ := on q' h1
      rw [show u (c q') = 1 from h2, one_smul, add_sub_cancel] at e
      exact c.injOn m s e
    refine ⟨φ '' W, by rw [← e]; exact φ.isOpenMap.image_mem_nhds hW, fun z g hg gW => ?_⟩
    apply (U φ.symm).injective
    rw [w.move ⟨mφ.2, mφ.1⟩ hg]
    refine he _ _ (smooth_comp w.atlas hg mφ.1) ?_
    show closure (Function.support (g ∘ φ)) ⊆ W
    rw [Function.support_comp_eq_preimage, ← φ.preimage_closure]
    exact fun y hy => by obtain ⟨y', hy', e⟩ := gW hy; rwa [← φ.injective e]
  have all : Z = univ := IsClopen.eq_univ ⟨cl, op⟩ ⟨p, W, hW, h⟩
  have m : q ∈ Z := by rw [all]; exact mem_univ q
  exact m

/-- There are smooth rates that are one near a place, nowhere negative, and zero outside a small surrounding. -/
theorem bump_at (a : Atlas P n) (fin : n ≤ ∞) {p : X} {W : Set X} (hW : W ∈ 𝓝 p) : ∃ χ : X → ℝ, Smooth P n χ ∧ (∀ q, 0 ≤ χ q) ∧ tsupport χ ⊆ W ∧ ∀ᶠ q in 𝓝 p, χ q = 1 := by
  obtain ⟨c, hc, s⟩ := a.cover p
  have O : c.target ∩ c.symm ⁻¹' W ∈ 𝓝 (c p) := inter_mem (c.open_target.mem_nhds (c.map_source s)) ((c.continuousAt_symm (c.map_source s)).preimage_mem_nhds (by rwa [c.left_inv s]))
  obtain ⟨u, K, hu, hK, KO, u0, u1⟩ := Bump.exists_bump (c p) O
  have KT : K ⊆ c.target := fun y hy => (KO hy).1
  have su := lift_smooth (a.fits hc) ((hu ⊤).of_le fin) u0 hK KT
  refine ⟨lift c u * lift c u, smooth_mul su su, fun q => mul_self_nonneg _, tsupport_mul_subset_left.trans ((closure_minimal (fun q hq => ?_) (closed hK KT)).trans (image_subset_iff.mpr fun y hy => (KO hy).2)), ?_⟩
  · by_contra o; exact hq (lift_off u0 o)
  · filter_upwards [c.open_source.mem_nhds s, (c.continuousAt s).eventually u1] with q hq h1
    have : lift c u q = 1 := (if_pos hq).trans h1
    show lift c u q * lift c u q = 1
    rw [this, one_mul]

/-- **What holds for rates near each place holds for all.** Smooth rates that are zero outside a compact set are a sum of finitely many, each of which differs from zero only near one place. -/
theorem pieces (a : Atlas P n) (fin : n ≤ ∞) {Q : (X → ℝ) → Prop} (zero : Q 0) (add : ∀ f g, Smooth P n f → Smooth P n g → Q f → Q g → Q (f + g)) {f : X → ℝ} (hf : Smooth P n f) (cpt : IsCompact (tsupport f)) (h : ∀ p ∈ tsupport f, ∃ W ∈ 𝓝 p, ∀ g, Smooth P n g → tsupport g ⊆ W → Q g) : Q f := by
  have b : ∀ p, ∃ χ : X → ℝ, Smooth P n χ ∧ (p ∈ tsupport f → ∀ g, Smooth P n g → tsupport g ⊆ tsupport χ → Q g) ∧ ∀ᶠ q in 𝓝 p, χ q = 1 := fun p => by
    obtain ⟨W, hW, he⟩ : ∃ W ∈ 𝓝 p, p ∈ tsupport f → ∀ g, Smooth P n g → tsupport g ⊆ W → Q g := by
      by_cases hp : p ∈ tsupport f
      · obtain ⟨W, hW, he⟩ := h p hp; exact ⟨W, hW, fun _ => he⟩
      · exact ⟨univ, univ_mem, fun hp' => absurd hp' hp⟩
    obtain ⟨χ, sχ, -, sup, nχ⟩ := bump_at a fin hW
    exact ⟨χ, sχ, fun hp g hg gs => he hp g hg (gs.trans sup), nχ⟩
  choose χ sχ eχ nχ using b
  obtain ⟨t, tf, ht⟩ := cpt.elim_nhds_subcover (fun p => {q | χ p q = 1}) fun p _ => nχ p
  have sc : ∀ r : ℝ, Smooth P n fun _ => r := fun r c _ y _ => contDiffAt_const
  classical
  have all : ∀ t : Finset X, (∀ p ∈ t, p ∈ tsupport f) → ∃ R : X → ℝ, Smooth P n R ∧ (∀ f, Smooth P n f → Q (f * R)) ∧ ∀ q, (∃ p ∈ t, χ p q = 1) → R q = 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨0, sc 0, fun f _ => by rw [mul_zero]; exact zero, fun q ⟨p, hp, _⟩ => absurd hp (Finset.notMem_empty p)⟩
    | insert a t _ ih =>
      intro hin
      obtain ⟨R, sR, eR, oR⟩ := ih fun p hp => hin p (Finset.mem_insert_of_mem hp)
      have sT : Smooth P n ((1 : X → ℝ) + (-1 : ℝ) • R) := smooth_add (sc 1) (smooth_smul sR _)
      refine ⟨R + ((1 : X → ℝ) + (-1 : ℝ) • R) * χ a, smooth_add sR (smooth_mul sT (sχ a)), fun f hf => ?_, fun q ⟨p, hp, h1⟩ => ?_⟩
      · rw [mul_add, ← mul_assoc]
        exact add _ _ (smooth_mul hf sR) (smooth_mul (smooth_mul hf sT) (sχ a)) (eR f hf) (eχ a (hin a (Finset.mem_insert_self a t)) _ (smooth_mul (smooth_mul hf sT) (sχ a)) tsupport_mul_subset_right)
      · show R q + (1 + (-1) * R q) * χ a q = 1
        rcases Finset.mem_insert.mp hp with rfl | hp
        · rw [h1]; ring
        · rw [oR q ⟨p, hp, h1⟩]; ring
  obtain ⟨R, -, eR, oR⟩ := all t tf
  have : f * R = f := funext fun q => by
    show f q * R q = f q
    by_cases hq : q ∈ tsupport f
    · obtain ⟨p, hp, h1⟩ := mem_iUnion₂.mp (ht hq)
      rw [oR q ⟨p, hp, h1⟩, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  rw [← this]; exact eR f hf

/-- **If all places are empty, no choice of clock rates does anything.** -/
theorem gather [CompactSpace X] (w : Constraints P n V U) (fin : n ≤ ∞) (h : ∀ p, ∃ W ∈ 𝓝 p, ∀ z, Empty P n V W z) {f : X → ℝ} (hf : Smooth P n f) (z : J) : V f z = z := by
  refine pieces w.atlas fin (Q := fun f => ∀ z, V f z = z) (fun z => ?_) (fun f g hf hg h h' z => by rw [w.add hf hg, h', h]) hf (isClosed_tsupport f).isCompact (fun p _ => ?_) z
  · have := (w.motion hf).none z
    rwa [show run V f 0 = V 0 by unfold run; rw [zero_smul]] at this
  · obtain ⟨W, hW, e⟩ := h p
    exact ⟨W, hW, fun g hg gW z => e z g hg gW⟩

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Clock rates that are not the same everywhere vary somewhere. -/
theorem varies [PreconnectedSpace X] (a : Atlas P n) (one : 1 ≤ n) {N : X → ℝ} (hN : Smooth P n N) {p q : X} (h : N p ≠ N q) : ∃ c ∈ P, ∃ p ∈ c.source, fderiv ℝ (fun y => N (c.symm y)) (c p) ≠ 0 := by
  by_contra no
  push_neg at no
  refine h (IsLocallyConstant.apply_eq_of_isPreconnected (IsLocallyConstant.iff_eventually_eq N |>.mpr fun x => ?_) isPreconnected_univ (mem_univ p) (mem_univ q))
  obtain ⟨c, hc, s⟩ := a.cover x
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source s))
  filter_upwards [c.open_source.mem_nhds s, (c.continuousAt s).preimage_mem_nhds (Metric.ball_mem_nhds _ ρ0)] with y hy hb
  have : N (c.symm (c y)) = N (c.symm (c x)) := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun y => N (c.symm y)) (convex_ball (c x) ρ).isPreconnected (fun y hy => ((hN c hc y (hρ hy)).differentiableAt one).differentiableWithinAt)
    (fun y hy => by have := no c hc (c.symm y) (c.map_target (hρ hy)); rwa [c.right_inv (hρ hy)] at this) hb (Metric.mem_ball_self ρ0)
  rwa [c.left_inv hy, c.left_inv s] at this

/-- Every place takes part, if the constraints do anything at all. -/
theorem everywhere [CompactSpace X] [PreconnectedSpace X] (w : Constraints P n V U) (one : 1 ≤ n) (fin : n ≤ ∞) (acts : ∃ f, Smooth P n f ∧ ∃ z, V f z ≠ z) {p : X} {W : Set X} (hW : W ∈ 𝓝 p) : ∃ z, ¬Empty P n V W z := by
  by_contra no
  push_neg at no
  obtain ⟨f, hf, z, hz⟩ := acts
  exact hz (gather w fin (spread w one fin hW no) hf z)

/-- **Clocks that do not all run at one rate never bring everything back.** Take a closed space of any shape and any number of dimensions, whose places do not act on each other, and let the constraints do anything at all. Then for every smooth choice of clock rates that is not the same everywhere, there is a choice of rates `g` that changes some state, and leaves alone every state that comes back. So no state that `g` changes ever comes back. -/
theorem forever [CompactSpace X] [PreconnectedSpace X] (w : Constraints P n V U) (one : 1 ≤ n) (fin : n ≤ ∞) (acts : ∃ f, Smooth P n f ∧ ∃ z, V f z ≠ z) {N : X → ℝ} (hN : Smooth P n N) {p q : X} (h : N p ≠ N q) :
    ∃ g, Smooth P n g ∧ (∃ z, V g z ≠ z) ∧ ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → ∀ z ∈ AllOrNone.Along (run V N) s, V g z = z := by
  obtain ⟨c, hc, p, hp, slope⟩ := varies w.atlas one hN h
  obtain ⟨W, hW, e⟩ := empty w one hN hc hp slope
  obtain ⟨z, hz⟩ := everywhere w one fin acts hW
  unfold Empty at hz
  push_neg at hz
  obtain ⟨g, hg, gW, gz⟩ := hz
  exact ⟨g, hg, ⟨z, gz⟩, fun s inf z hz => e s inf z hz g hg gW⟩

/-- **Where every place takes part, nothing comes back.** Let every state other than zero be changed by some rates near every place. This holds for the quantum states of the geometry of space in general relativity with dust, if there is dust at every place: there the energy densities of the geometry commute, and `V N` moves the dust clock at the place `p` on by `N p`.
    Then for every smooth choice of clock rates that is not the same everywhere, no state other than zero comes back, along any times whatever. The space may be open or closed. -/
theorem dust [PreconnectedSpace X] (w : Constraints P n V U) (one : 1 ≤ n) (all : ∀ p, ∀ W ∈ 𝓝 p, ∀ z, Empty P n V W z → z = 0) {N : X → ℝ} (hN : Smooth P n N) {p q : X} (h : N p ≠ N q) {z : J} (z0 : z ≠ 0) {s : ℕ → ℝ} (inf : Tendsto (fun n => |s n|) atTop atTop) : z ∉ AllOrNone.Along (run V N) s := fun back => by
  obtain ⟨c, hc, p, hp, slope⟩ := varies w.atlas one hN h
  obtain ⟨W, hW, e⟩ := empty w one hN hc hp slope
  exact z0 (all p W hW z (e s inf z back))

/-- **One state that never comes back, whatever the clocks**, as long as they do not all run at one rate. -/
theorem one_state [CompleteSpace J] [CompactSpace X] [PreconnectedSpace X] [SecondCountableTopology X] (w : Constraints P n V U) (one : 1 ≤ n) (fin : n ≤ ∞) (acts : ∃ f, Smooth P n f ∧ ∃ z, V f z ≠ z) :
    ∃ z : J, ∀ N, Smooth P n N → (∃ p q, N p ≠ N q) → ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → z ∉ AllOrNone.Along (run V N) s := by
  obtain ⟨B, cB, nB, hB⟩ := TopologicalSpace.exists_countable_basis X
  let F : B → Submodule ℂ J := fun W => ⨅ g : {g : X → ℝ // Smooth P n g ∧ tsupport g ⊆ W}, LinearMap.eqLocus (V g).toLinearMap LinearMap.id
  have mF : ∀ W z, z ∈ F W ↔ Empty P n V W z := fun W z => by
    simp only [F, Submodule.mem_iInf]
    exact ⟨fun h g hg gW => h ⟨g, hg, gW⟩, fun h g => h g g.2.1 g.2.2⟩
  have cF : ∀ W, IsClosed (F W : Set J) := fun W => by
    have : (F W : Set J) = ⋂ g : {g : X → ℝ // Smooth P n g ∧ tsupport g ⊆ W}, {z | V g z = z} := by ext z; rw [SetLike.mem_coe, mF, mem_iInter]; exact ⟨fun h g => h g g.2.1 g.2.2, fun h g hg gW => h ⟨g, hg, gW⟩⟩
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (V g).continuous continuous_id
  haveI : Countable B := cB.to_subtype
  have ex : ∃ z : J, ∀ W : B, z ∉ F W := by
    by_contra no
    push_neg at no
    obtain ⟨W, hW⟩ := nonempty_interior_of_iUnion_of_closed cF (eq_univ_of_forall fun z => mem_iUnion.mpr (no z))
    have top : F W = ⊤ := Submodule.eq_top_of_nonempty_interior' _ hW
    obtain ⟨p, hp⟩ : (W : Set X).Nonempty := nonempty_iff_ne_empty.mpr fun e => nB (e ▸ W.2)
    obtain ⟨z, hz⟩ := everywhere w one fin acts ((hB.isOpen W.2).mem_nhds hp)
    exact hz ((mF W z).mp (by rw [top]; exact Submodule.mem_top))
  obtain ⟨z, hz⟩ := ex
  refine ⟨z, fun N hN ⟨p, q, h⟩ s inf back => ?_⟩
  obtain ⟨c, hc, p, hp, slope⟩ := varies w.atlas one hN h
  obtain ⟨W, hW, e⟩ := empty w one hN hc hp slope
  obtain ⟨B', hB', -, BW⟩ := hB.mem_nhds_iff.mp hW
  exact hz ⟨B', hB'⟩ ((mF _ z).mpr fun g hg gB => e s inf z back g hg (gB.trans BW))

/-- **A state of the universe that obeys every constraint at once**: no choice of clock rates changes it, and no move of space. It is defined on a set `D` of states that has some near every state, all of which have an energy for every choice of rates. It may be a state vector in `D` or, as is usual, no state vector at all. -/
structure Solves (P : Set (OpenPartialHomeomorph X E)) (n : WithTop ℕ∞) (V : (X → ℝ) → J →ₗᵢ[ℂ] J) (U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J) (D : Submodule ℂ J) (ψ : D →ₗ[ℂ] ℂ) : Prop where
  dense : Dense (D : Set J)
  energies : ∀ N, Smooth P n N → D ≤ Dom (run V N)
  proper : Decided.State ψ
  rates : ∀ N, Smooth P n N → ∀ d : D, ∃ h : V N (d : J) ∈ D, ψ ⟨_, h⟩ = ψ d
  space : ∀ φ, Move P n φ → ∀ d : D, ∃ h : U φ (d : J) ∈ D, ψ ⟨_, h⟩ = ψ d

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem Solves.world (w : Constraints P n V U) {D : Submodule ℂ J} {ψ : D →ₗ[ℂ] ℂ} (h : Solves P n V U D ψ) {N : X → ℝ} (hN : Smooth P n N) :
    World (run V N) D.subtypeₗᵢ (fun s d => ⟨run V N s (d : J), (h.rates _ (smooth_smul hN s) d).1⟩) (gen (run V N) ∘ₗ Submodule.inclusion (h.energies N hN)) ψ :=
  { none := (w.motion hN).none, add := (w.motion hN).add, cont := (w.motion hN).cont, energy := fun d => hasDerivAt_gen (Submodule.inclusion (h.energies N hN) d), stays := fun _ _ => rfl, still := fun s d => (h.rates _ (smooth_smul hN s) d).2 }

/-- **Time for every choice of clocks but one.** Take a closed space of any shape and any number of dimensions, whose places do not act on each other, let the constraints do anything at all, and take any state of the universe that obeys all of them.
    Then for every smooth choice of clock rates that is not the same everywhere, almost all questions tell time and law, for ever, and they tell one time. Only for clocks that all run at one rate can this fail. -/
theorem clocks [CompactSpace X] [PreconnectedSpace X] (w : Constraints P n V U) (one : 1 ≤ n) (fin : n ≤ ∞) (acts : ∃ f, Smooth P n f ∧ ∃ z, V f z ≠ z) {D : Submodule ℂ J} {ψ : D →ₗ[ℂ] ℂ} (h : Solves P n V U D ψ)
    {N : X → ℝ} (hN : Smooth P n N) {p q : X} (uneven : N p ≠ N q) {S : Type} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells (run V N) D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (run V N) D.subtypeₗᵢ (q s) (q s')} := by
  obtain ⟨g, hg, ⟨z, hz⟩, e⟩ := forever w one fin acts hN uneven
  have ex : ∃ d : D, V g (d : J) ≠ d := by
    by_contra no
    push_neg at no
    exact hz (h.dense.induction (P := fun z => V g z = z) (fun y hy => no ⟨y, hy⟩) (isClosed_eq (V g).continuous continuous_id) z)
  obtain ⟨d, hd⟩ := ex
  have dr : DenseRange D.subtypeₗᵢ := by
    show Dense (Set.range fun d : D => (d : J))
    rw [show Set.range (fun d : D => (d : J)) = (D : Set J) from Subtype.range_coe]; exact h.dense
  exact Chance.many (h.world w hN) dr h.proper (x := d) (fun s inf back => hd (e s inf _ back)) k

end space

#print axioms untouched
#print axioms empty
#print axioms spread
#print axioms pieces
#print axioms gather
#print axioms forever
#print axioms dust
#print axioms one_state
#print axioms clocks
end Uneven
