import Hubble
import Stretched

/- A universe with infinitely many quantities. Let the states fall into any number of sectors `b`, and let the constraint not lead from one sector to another. An example is light: there is one sector for every way to give each of its infinitely many waves a number of quanta. One sector in which some state never comes back is enough for time in the whole universe. -/
namespace Sectors
open Kasner MeasureTheory Generate Byparts Founded Solved Bare Beats Drift Hubble Stretched
open scoped InnerProductSpace ComplexConjugate Topology

variable {I : Type*} [Fintype I] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {B : Type*}

/-- **The sectors.** The sector `b` has a copy `j b f` of every wave function `f`. States of different sectors exclude each other, and all sectors together come close to every state. -/
structure Split (j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) : Prop where
  apart : ∀ b c, b ≠ c → ∀ f g, ⟪j b f, j c g⟫_ℂ = 0
  full : Dense (Submodule.span ℂ (⋃ b, Set.range (j b)) : Set J)

variable {j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J}

/-- States with a wave function in each of finitely many sectors. -/
noncomputable def join (j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) : (B →₀ State (volume : Measure (I → ℝ))) →ₗ[ℂ] J := Finsupp.lsum ℂ fun b => (j b).toLinearMap

theorem join_single (b : B) (f : State (volume : Measure (I → ℝ))) : join j (Finsupp.single b f) = j b f := by simp [join]

theorem mir_zero : mir I 0 = 0 := LinearMap.map_zero _

/-- The mirror image in every sector. -/
noncomputable def mirrors : (B →₀ State (volume : Measure (I → ℝ))) →ₛₗ[starRingEnd ℂ] (B →₀ State (volume : Measure (I → ℝ))) where
  toFun f := f.mapRange (mir I) mir_zero
  map_add' f g := Finsupp.mapRange_add (fun a b => map_add (mir I) a b) f g
  map_smul' z f := Finsupp.ext fun b => by
    rw [Finsupp.mapRange_apply, Finsupp.smul_apply, map_smulₛₗ, Finsupp.smul_apply, Finsupp.mapRange_apply]

theorem mirrors_single (b : B) (f : State (volume : Measure (I → ℝ))) : mirrors (Finsupp.single b f) = Finsupp.single b (mir I f) := Finsupp.mapRange_single (hf := mir_zero)

theorem mirrors_twice (f : B →₀ State (volume : Measure (I → ℝ))) : mirrors (mirrors f) = f := Finsupp.ext fun b => by
  show mir I (mir I (f b)) = f b
  exact Kasner.ext fun x => Complex.conj_conj _

theorem mirrors_inner (s : Split j) (f g : B →₀ State (volume : Measure (I → ℝ))) : ⟪join j (mirrors f), join j (mirrors g)⟫_ℂ = ⟪join j g, join j f⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => rw [map_add, map_add, inner_add_left, h, h', map_add, inner_add_right]
  | single b f =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' h h' => rw [map_add, map_add, inner_add_right, h, h', map_add, inner_add_left]
    | single c g =>
      rw [mirrors_single, mirrors_single, join_single, join_single, join_single, join_single]
      rcases eq_or_ne b c with rfl | n
      · rw [(j b).inner_map_map, (j b).inner_map_map]
        exact inner_K (fun x y => map_add (mir I) x y) (fun z x => map_smulₛₗ (mir I) z x) mir_norm f g
      · rw [s.apart b c n, s.apart c b n.symm]

theorem join_inj (s : Split j) : Function.Injective (join j) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f h
  refine Finsupp.ext fun b => ?_
  have : ∀ g : B →₀ State (volume : Measure (I → ℝ)), ⟪j b (f b), join j g⟫_ℂ = ⟪j b (f b), j b (g b)⟫_ℂ := fun g => by
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' h h' => rw [map_add, inner_add_right, h, h', Finsupp.add_apply, map_add, inner_add_right]
    | single c g =>
      rw [join_single]
      rcases eq_or_ne c b with rfl | n
      · rw [Finsupp.single_eq_same]
      · rw [s.apart b c n.symm, Finsupp.single_eq_of_ne n.symm, map_zero, inner_zero_right]
  have := this f
  rw [h, inner_zero_right] at this
  exact (j b).injective ((inner_self_eq_zero (𝕜 := ℂ).mp this.symm).trans (map_zero (j b)).symm)

variable [CompleteSpace J]

/-- What has to be shown for an energy operator, when the states come from a space `X` without a length of its own, by a map `T`. The states on which the constraint `a` is given come from `Y`. -/
theorem exists_from {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {T : X →ₗ[ℂ] J} (inj : Function.Injective T) (dense : DenseRange T) {i a : Y →ₗ[ℂ] X} (ii : Function.Injective i) (fills : ∀ x (ε : ℝ), 0 < ε → ∃ y, dist (T x) (T (i y)) < ε)
    (sym : ∀ f g, ⟪T (a f), T (i g)⟫_ℂ = ⟪T (i f), T (a g)⟫_ℂ) {m : X →ₛₗ[starRingEnd ℂ] X} (mm : ∀ x, m (m x) = x) (mi : ∀ x y, ⟪T (m x), T (m y)⟫_ℂ = ⟪T y, T x⟫_ℂ) {c : Y → Y} (ci : ∀ f, m (i f) = i (c f)) (ca : ∀ f, m (a f) = a (c f)) :
    ∃ V : ℝ → J →ₗᵢ[ℂ] J, (∀ x, V 0 x = x) ∧ (∀ s t x, V (s + t) x = V s (V t x)) ∧ (∀ x, Continuous fun t => V t x) ∧ ∀ f, HasDerivAt (fun t => V t (T (i f))) (-Complex.I • T (a f)) 0 := by
  let E := LinearEquiv.ofInjective T inj
  let P : (LinearMap.range T) →ₗᵢ[ℂ] J := (LinearMap.range T).subtypeₗᵢ
  let M : LinearMap.range T →ₛₗ[starRingEnd ℂ] LinearMap.range T :=
    { toFun := fun x => E (m (E.symm x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun z x => by rw [map_smul, map_smulₛₗ, map_smul] }
  have mE : ∀ f, M (E f) = E (m f) := fun f => by show E (m (E.symm (E f))) = _; rw [E.symm_apply_apply]
  have MM : ∀ x, M (M x) = x := fun x => by
    obtain ⟨f, rfl⟩ := E.surjective x
    rw [mE, mE, mm]
  have Mn : ∀ x, ‖M x‖ = ‖x‖ := fun x => by
    obtain ⟨f, rfl⟩ := E.surjective x
    rw [mE]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h : ⟪T (m f), T (m f)⟫_ℂ = ⟪T f, T f⟫_ℂ := mi f f
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    show ‖T (m f)‖ ^ 2 = ‖T f‖ ^ 2
    exact_mod_cast h
  let S : Y →ₗ[ℂ] LinearMap.range T := E.toLinearMap ∘ₗ i
  let F := LinearEquiv.ofInjective S (E.injective.comp ii)
  let H : LinearMap.range S →ₗ[ℂ] LinearMap.range T := (E.toLinearMap ∘ₗ a) ∘ₗ F.symm.toLinearMap
  have hH : ∀ f, H ⟨S f, f, rfl⟩ = E (a f) := fun f => by
    show E (a (F.symm ⟨S f, f, rfl⟩)) = _
    rw [show F.symm ⟨S f, f, rfl⟩ = f from F.symm_apply_apply f]
  have mem : ∀ f : LinearMap.range S, M f ∈ LinearMap.range S := by
    rintro ⟨_, f, rfl⟩
    exact ⟨c f, by show E (i (c f)) = M (E (i f)); rw [mE, ci]⟩
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_motion (j := P) (Dense.mono (by rintro _ ⟨x, rfl⟩; exact ⟨⟨T x, x, rfl⟩, rfl⟩) dense) (C := LinearMap.range S) (fun x => by
      obtain ⟨f, rfl⟩ := E.surjective x
      rw [Metric.mem_closure_iff]
      intro ε e
      obtain ⟨g, h⟩ := fills f ε e
      exact ⟨S g, ⟨g, rfl⟩, h⟩) H (by
      rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
      rw [hH, hH]
      exact sym f g) M M Mn MM MM mem mem (by
      rintro ⟨_, f, rfl⟩
      have q : (⟨M (S f), mem ⟨S f, f, rfl⟩⟩ : LinearMap.range S) = ⟨S (c f), c f, rfl⟩ := Subtype.ext (by show M (E (i f)) = E (i (c f)); rw [mE, ci])
      show H ⟨M (S f), _⟩ = M (H ⟨S f, f, rfl⟩)
      rw [q, hH, hH, mE, ca])
  refine ⟨V, V0, Va, Vc, fun f => ?_⟩
  have := d ⟨S f, f, rfl⟩
  rw [hH] at this
  exact this

omit [CompleteSpace J] in
theorem join_dense (s : Split j) : DenseRange (join j) := by
  refine Dense.mono (show (Submodule.span ℂ (⋃ b, Set.range (j b)) : Set J) ⊆ (LinearMap.range (join j) : Set J) from ?_) s.full
  refine Submodule.span_le.mpr (Set.iUnion_subset fun b => ?_)
  rintro _ ⟨f, rfl⟩
  exact ⟨Finsupp.single b f, join_single b f⟩

/-- The smooth states in finitely many sectors. -/
noncomputable def plain : (B →₀ smooth I) →ₗ[ℂ] (B →₀ State (volume : Measure (I → ℝ))) := Finsupp.mapRange.linearMap (smooth I).subtype

theorem plain_single (b : B) (f : smooth I) : plain (Finsupp.single b f) = Finsupp.single b f.1 := Finsupp.mapRange_single (hf := LinearMap.map_zero _)

omit [CompleteSpace J] in
/-- They come close to every state. -/
theorem plain_fills (x : B →₀ State (volume : Measure (I → ℝ))) : ∀ ε : ℝ, 0 < ε → ∃ y, dist (join j x) (join j (plain y)) < ε := by
  induction x using Finsupp.induction_linear with
  | zero => exact fun ε e => ⟨0, by rwa [map_zero plain, dist_self]⟩
  | add f g h h' =>
    intro ε e
    obtain ⟨y, hy⟩ := h (ε / 2) (half_pos e)
    obtain ⟨z, hz⟩ := h' (ε / 2) (half_pos e)
    refine ⟨y + z, ?_⟩
    rw [map_add, map_add, map_add]
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)
  | single b f =>
    intro ε e
    obtain ⟨g, hg, h⟩ := close f (half_pos e)
    refine ⟨Finsupp.single b ⟨g, hg⟩, ?_⟩
    rw [plain_single, join_single, join_single, (j b).dist_map, dist_eq_norm]
    exact h.trans_lt (half_lt_self e)

/-- The constraint in all sectors. -/
noncomputable def every (A : B → smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ))) : (B →₀ smooth I) →ₗ[ℂ] (B →₀ State (volume : Measure (I → ℝ))) := Finsupp.lsum ℂ fun b => Finsupp.lsingle b ∘ₗ A b

theorem every_single (A : B → smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ))) (b : B) (f : smooth I) : every A (Finsupp.single b f) = Finsupp.single b (A b f) := by simp [every]

omit [CompleteSpace J] in
theorem every_swap (s : Split j) {A : B → smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ))} (sym : ∀ b f g, ⟪A b f, g.1⟫_ℂ = ⟪f.1, A b g⟫_ℂ) (f g : B →₀ smooth I) : ⟪join j (every A f), join j (plain g)⟫_ℂ = ⟪join j (plain f), join j (every A g)⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => rw [map_add, map_add, inner_add_left, h, h', map_add, map_add, inner_add_left]
  | single b f =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' h h' => rw [map_add, map_add, inner_add_right, h, h', map_add, map_add, inner_add_right]
    | single c g =>
      rw [plain_single, plain_single, every_single, every_single, join_single, join_single, join_single, join_single]
      rcases eq_or_ne b c with rfl | n
      · rw [(j b).inner_map_map, (j b).inner_map_map, sym]
      · rw [s.apart b c n, s.apart b c n]

/-- The mirror image of the smooth states. -/
noncomputable def mirrored : (B →₀ smooth I) →+ (B →₀ smooth I) := Finsupp.mapRange.addMonoidHom
  { toFun := fun f => ⟨mir I f.1, mirror_smooth f.2⟩
    map_zero' := Subtype.ext mir_zero
    map_add' := fun x y => Subtype.ext (map_add (mir I) x.1 y.1) }

theorem mirrored_single (b : B) (f : smooth I) : mirrored (Finsupp.single b f) = Finsupp.single b ⟨mir I f.1, mirror_smooth f.2⟩ := Finsupp.mapRange_single (hf := Subtype.ext mir_zero)

/-- **There is an energy operator** for all sectors together, when the constraint is symmetric and real in each. There may be infinitely many sectors, and their energies need not have a limit. -/
theorem exists_all (s : Split j) (A : B → smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ))) (sym : ∀ b f g, ⟪A b f, g.1⟫_ℂ = ⟪f.1, A b g⟫_ℂ) (real : ∀ b (f : smooth I), A b ⟨mir I f.1, mirror_smooth f.2⟩ = mir I (A b f)) :
    ∃ V : ℝ → J →ₗᵢ[ℂ] J, (∀ x, V 0 x = x) ∧ (∀ s t x, V (s + t) x = V s (V t x)) ∧ (∀ x, Continuous fun t => V t x) ∧ ∀ b (f : smooth I), HasDerivAt (fun t => V t (j b f.1)) (-Complex.I • j b (A b f)) 0 := by
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_from (join_inj s) (join_dense s) (i := plain) (a := every A) (Finsupp.mapRange_injective _ (LinearMap.map_zero _) Subtype.val_injective) plain_fills (every_swap s sym) (m := mirrors) mirrors_twice (mirrors_inner s) (c := mirrored) (fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add f g h h' => simp only [map_add, h, h']
      | single b f => rw [plain_single, mirrors_single, mirrored_single, plain_single]) fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add f g h h' => simp only [map_add, h, h']
      | single b f => rw [every_single, mirrors_single, mirrored_single, every_single, real]
  refine ⟨V, V0, Va, Vc, fun b f => ?_⟩
  have := d (Finsupp.single b f)
  rwa [plain_single, every_single, join_single, join_single] at this

/-! ### A positive cosmological constant -/

variable [DecidableEq I] {A L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ : (I → ℝ) → ℝ} {D : B → (I → ℝ) → ℝ}

omit [CompleteSpace J] in
/-- **One sector is enough.** Let the energy operator do in one sector what the constraint of a universe with a positive cosmological constant says. Nothing is said about the other sectors, not even that the energy operator does not lead from one to another. There are states that never change, and in each of them almost all questions about the whole universe tell time and law for ever, and they tell one time. -/
theorem one [CompleteSpace J] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {D : (I → ℝ) → ℝ} (c : Universe A L p Λ P G₁ G₀ D) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (flux P (energy A Λ G₁ G₀ D)) V) (m : Motion V) :
    (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m := by
  obtain ⟨a₀, h₀⟩ := c.some
  have s0 : 0 < Λ / (9 * p) := div_pos c.lam (by linarith [c.pos])
  have hs : Λ = 9 * p * √(Λ / (9 * p)) ^ 2 := by rw [Real.sq_sqrt s0.le]; field_simp [c.pos.ne']
  have v0 : 0 < 6 * p * √(Λ / (9 * p)) := mul_pos (by linarith [c.pos]) (Real.sqrt_pos.mpr s0)
  have cW : Continuous (energy A Λ G₁ G₀ D) := (((continuous_const.mul (continuous_finset_sum _ fun a _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))).add c.curve.continuous).add c.rest.continuous).add c.cont
  have d0 : (6 * p * √(Λ / (9 * p))) • up A ≠ 0 := fun e => by
    have := congrFun e a₀
    rw [Pi.smul_apply, up, if_pos h₀, smul_eq_mul, mul_one] at this
    exact v0.ne' this
  have ca := c.carries h₀ v0 rfl hs
  obtain ⟨ψ, ψ0, still⟩ := unchanging m.none m.add m.cont fun _ ε0 => null c.even c.factor cW (c.wave_smooth (a₀ := a₀) _ _) ca e ε0
  obtain ⟨x, hx⟩ := away c.even c.factor cW (c.wave_smooth (a₀ := a₀) _ _) d0 ca e still
  exact ⟨⟨ψ, ψ0, still⟩, m.clocks hx⟩

/-- **Time with infinitely many sectors.** Let each sector be a universe with the same positive cosmological constant, the same matter and the same space, and with any energy `D b` that dies out. There is an energy operator for all sectors together. Whichever one takes, there are states that never change, and in each of them almost all questions tell time and law for ever, and they tell one time. -/
theorem emerges [Nonempty B] (s : Split j) (c : ∀ b, Universe A L p Λ P G₁ G₀ (D b)) :
    (∃ V, ∀ b, Energy (j b) (flux P (energy A Λ G₁ G₀ (D b))) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ b, Energy (j b) (flux P (energy A Λ G₁ G₀ (D b))) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m := by
  have cW : ∀ b, Continuous (energy A Λ G₁ G₀ (D b)) := fun b => (((continuous_const.mul (continuous_finset_sum _ fun a _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))).add (c b).curve.continuous).add (c b).rest.continuous).add (c b).cont
  refine ⟨?_, fun V m e => one (c (Classical.arbitrary B)) (e _) m⟩
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_all s (fun b => fluxed (c b).factor (cW b)) (fun b => fluxed_swap (c b).even (c b).factor (cW b)) fun b f => Kasner.ext fun x => by
    show flux P (energy A Λ G₁ G₀ (D b)) (fun x => conj (f.1 x)) x = conj (flux P (energy A Λ G₁ G₀ (D b)) f.1 x)
    exact flux_mirror f.1 x
  refine ⟨V, fun b => ⟨V0, Va, Vc, fun f g fs hg => ?_⟩⟩
  have := d b ⟨f, fs⟩
  rwa [show fluxed (c b).factor (cW b) ⟨f, fs⟩ = g from Kasner.ext fun x => (hg x).symm] at this

/-! ### Light with all its waves -/

/-- The factors of the squares of the momenta, with `8πG = 1`: of the logarithm of the size, and of a field without mass. -/
noncomputable def factor (i j : Fin 2) (y : Fin 2 → ℝ) : ℝ := if i = j then ![1 / 12, -1 / 2] i * Real.exp (-3 * y 0) else 0

/-- An evenly expanding universe with the curvature `κ`, with matter whose mass may depend on the field, and with an energy `k` that goes as one over the size. -/
theorem whole {Λ : ℝ} (lam : 0 < Λ) (κ : ℝ) {M : ℝ → ℝ} (sM : ContDiff ℝ 2 M) (k : ℝ) :
    Universe {0} ∅ (1 / 12) Λ factor (fun y => κ * Real.exp (y 0)) (fun y => M (y 1)) fun y => Real.exp (-y 0) * k where
  some := ⟨0, by simp⟩
  apart i h := by simp at h
  pos := by norm_num
  lam := lam
  even i j y := by
    unfold factor
    by_cases h : i = j
    · rw [h]
    · rw [if_neg h, if_neg fun e => h e.symm]
  factor i j := by
    unfold factor; split_ifs
    · exact contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℝ _)).exp
    · exact contDiff_const
  curve := contDiff_const.mul (contDiff_apply ℝ ℝ _).exp
  rest := sM.comp (contDiff_apply ℝ ℝ _)
  cont := by fun_prop
  size a h j y := by
    rw [Finset.mem_singleton] at h; subst h
    unfold factor; rfl
  heavy i j _ _ _ y s := by
    unfold factor
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, up, Finset.mem_singleton, if_true, smul_eq_mul, mul_one]
      rw [mul_add, Real.exp_add]; ring
    · rw [mul_zero]
  light i hi := by simp at hi
  curves y s := by
    simp only [Pi.add_apply, Pi.smul_apply, up, Finset.mem_singleton, if_true, smul_eq_mul, mul_one, one_mul]
    rw [Real.exp_add]; ring
  rests y s := by
    simp [up]
  alone₁ i hi := by simp at hi
  alone₀ i hi := by simp at hi
  thins := by
    refine (Scales.grows (m := -1) (fun y s => ?_) (by fun_prop)).dies (by norm_num)
    simp only [Pi.add_apply, Pi.smul_apply, up, Finset.mem_singleton, if_true, smul_eq_mul, mul_one]
    rw [neg_add, Real.exp_add, neg_one_mul]; ring

/-- The energy of light, times the size of the universe. The wave `w` holds `n w` quanta, and each of them has the energy `ω w`. All but finitely many waves are empty. `E₀` is the energy of the empty waves together. -/
noncomputable def load {W : Type*} (ω : W → ℝ) (E₀ : ℝ) (n : W →₀ ℕ) : ℝ := E₀ + n.sum fun w m => m * ω w

/-- **Time with light as a quantum field, with all its waves.** Space is continuous, evenly curved, and may be closed. Light in it is a sum of waves `w`, of which there are infinitely many. There is one sector for each way to give the waves numbers of quanta. The energy of light goes as one over the size. There is a positive cosmological constant, a field without mass, and matter whose mass may depend on this field, all in the time of clocks that are carried along.
    The same holds for every kind of matter whose laws contain no length, however strongly it acts on itself, with its levels of energy in place of `load`: see `emerges` and `whole`. -/
theorem light {W : Type*} (ω : W → ℝ) (E₀ : ℝ) {j : (W →₀ ℕ) → State (volume : Measure (Fin 2 → ℝ)) →ₗᵢ[ℂ] J} (s : Split j) {Λ : ℝ} (lam : 0 < Λ) (κ : ℝ) {M : ℝ → ℝ} (sM : ContDiff ℝ 2 M) :
    let rule := fun n => flux factor (energy {0} Λ (fun y => κ * Real.exp (y 0)) (fun y => M (y 1)) fun y => Real.exp (-y 0) * load ω E₀ n)
    (∃ V, ∀ n, Energy (j n) (rule n) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ n, Energy (j n) (rule n) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m :=
  emerges s fun _ => whole lam κ sM _

#print axioms exists_all
#print axioms one
#print axioms emerges
#print axioms light
end Sectors
