import Sectors

/- Quantum fields with all their waves that act on one another, in a universe with a positive cosmological constant. The constraint may lead from one sector to others: quanta are made and taken up. If what leads out of one sector dies out as the universe grows, there is time for ever. -/
namespace Coupled
open Kasner MeasureTheory Filter Metric Flight Generate Byparts Founded Solved Bare Beats Drift Hubble Stretched Sectors
open scoped InnerProductSpace ComplexConjugate Topology

variable {I : Type*} [Fintype I] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {B : Type*}

/-- A factor that is small where the wave function is not zero makes it short. -/
theorem mul_le {z : (I → ℝ) → ℂ} (cz : Continuous z) (f : State (volume : Measure (I → ℝ))) {M : ℝ} (M0 : 0 ≤ M) (h : ∀ x, f x ≠ 0 → ‖z x‖ ≤ M) : ‖mul cz f‖ ≤ M * ‖f‖ := by
  refine bound M0 fun x => ?_
  show ‖z x * f x‖ ≤ M * ‖f x‖
  by_cases q : f x = 0
  · rw [q]; simp
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h x q) (norm_nonneg _)

section leak
variable [DecidableEq I] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {P : I → I → (I → ℝ) → ℝ} {W S : (I → ℝ) → ℝ} {d : I → ℝ} {X : State (volume : Measure (I → ℝ)) → J} {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The energy operator does to the states of the sector `j` what the constraint `A` says. Beyond that it leads to the states `X f` anywhere else. -/
def Leaks (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (A : ((I → ℝ) → ℂ) → (I → ℝ) → ℂ) (X : State (volume : Measure (I → ℝ)) → J) (V : ℝ → J →ₗᵢ[ℂ] J) : Prop :=
  ∀ f g : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 f → (∀ x, g x = A f x) → HasDerivAt (fun t => V t (j f)) (-Complex.I • (j g + X f)) 0

/-- What leads out of the sector dies out for every state that is carried along. -/
def Thin (cS : Continuous S) (d : I → ℝ) (X : State (volume : Measure (I → ℝ)) → J) : Prop :=
  ∀ g : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 g → ∃ T K : ℝ, 0 ≤ K ∧ ∀ t, T ≤ t → ‖X (carry cS d g t)‖ ≤ K / t ^ 2

omit [DecidableEq I] in
theorem Leaks.gen (e : Leaks j A X V) {f g : State (volume : Measure (I → ℝ))} (fs : ContDiff ℝ 2 f) (hg : ∀ x, g x = A f x) : ∃ d : Dom V, ins V d = j f ∧ Generate.gen V d = j g + X f := by
  obtain ⟨h, q⟩ := gen_eq (e f g fs hg)
  exact ⟨⟨j f, h⟩, rfl, q⟩

/-- **A leak that dies out does no harm.** The state that is carried along never comes back. -/
theorem away (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (sS : ContDiff ℝ 2 S) (d0 : d ≠ 0) (ca : Carries P W S d) (m : Motion V) (e : Leaks j (flux P W) X V) (thin : Thin sS.continuous d X)
    {ψ : Dom V →ₗ[ℂ] ℂ} (still : ∀ t x, ψ (move V m.add t x) = ψ x) : ∃ x : Dom V, Away V (ins V) x := by
  obtain ⟨g, gs, g0, -⟩ := Origin.bump (0 : I → ℝ) one_pos
  have g1 : ContDiff ℝ 1 g := gs.of_le one_le_two
  have N0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  obtain ⟨T, B, T0, B0, fa⟩ := fades ca gs
  obtain ⟨T', K, K0, le⟩ := thin g gs
  obtain ⟨r, r0, hr⟩ := far g
  let t₀ := max (max T T') (2 * (B + K) / ‖g‖)
  have tT : T ≤ t₀ := (le_max_left _ _).trans (le_max_left _ _)
  have tT' : T' ≤ t₀ := (le_max_right _ _).trans (le_max_left _ _)
  have t1 : 0 < t₀ := T0.trans_le tT
  have tB : (B + K) / t₀ ≤ ‖g‖ / 2 := by
    rw [div_le_iff₀ t1]
    have := le_max_right (max T T') (2 * (B + K) / ‖g‖)
    rw [div_le_iff₀ N0] at this
    show B + K ≤ ‖g‖ / 2 * t₀
    linarith
  have ch : ∀ t, ∃ x : Dom V, ins V x = j (carry sS.continuous d g t) ∧ Generate.gen V x = j (fluxed sP cW ⟨carry sS.continuous d g t, carry_smooth sS d gs t⟩) + X (carry sS.continuous d g t) := fun t => e.gen (carry_smooth sS d gs t) fun x => rfl
  choose u hu Hu using ch
  let v : ℝ → State (volume : Measure (I → ℝ)) := fun t => paced sS.continuous d g g1 t
  have D0 : 0 < ‖d‖ := norm_pos_iff.mpr d0
  refine ⟨u t₀, Escapes.away (world m.none m.add m.cont still) (u := u) (v := fun t => j (v t)) (t₀ := t₀) (T := t₀ + (2 * r + 1) / ‖d‖) (r := ‖g‖ / 2) (δ := ‖g‖ / 2) (b := fun t => (B + K) / t₀ - (B + K) / t) (b' := fun t => (B + K) / t ^ 2) (fun t _ => ?_) (by simp) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (half_pos N0) fun t ht => ?_⟩
  · rw [show (fun t => ins V (u t)) = fun t => j (carry sS.continuous d g t) from funext hu]
    exact (j.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (carry_path sS d g1 t (paced_at sS.continuous d g g1 t))
  · have tp : 0 < t := t1.trans_le ht
    have := ((hasDerivAt_inv tp.ne').const_mul (B + K)).const_sub ((B + K) / t₀)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [div_eq_mul_inv])
    field_simp
  · rw [Hu, smul_add, ← add_assoc, ← map_smul, ← map_add]
    show _ ≤ (B + K) / t ^ 2
    rw [add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [j.norm_map]
      refine fa t (tT.trans ht) _ fun x => ?_
      show paced sS.continuous d g g1 t x + Complex.I * flux P W (ride S d g t) x = _
      rw [paced_at, ride_flux even sP sS d gs]
    · rw [norm_smul, Complex.norm_I, one_mul]; exact le t (tT'.trans ht)
  · have : 0 ≤ (B + K) / t := div_nonneg (add_nonneg B0 K0) (t1.trans_le ht).le
    show (B + K) / t₀ - (B + K) / t ≤ _; linarith
  · rw [← (ins V).norm_map, map_sub, hu, hu, ← map_sub, j.norm_map]
    have o : ⟪carry sS.continuous d g t, carry sS.continuous d g t₀⟫_ℂ = 0 := by
      rw [inner_eq]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      show conj (g (x - t • d) * phase (-S x)) * (g (x - t₀ • d) * phase (-S x)) = 0
      by_cases a : r < ‖x - t • d‖
      · rw [image_eq_zero_of_notMem_tsupport (hr _ a)]; simp
      · rw [image_eq_zero_of_notMem_tsupport (hr (x - t₀ • d) ?_)]; · simp
        have q : ‖(t - t₀) • d‖ ≤ ‖x - t₀ • d‖ + ‖x - t • d‖ := by
          rw [show (t - t₀) • d = (x - t₀ • d) - (x - t • d) by rw [sub_smul]; abel]; exact norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs] at q
        have p : (2 * r + 1) / ‖d‖ ≤ t - t₀ := by linarith
        rw [div_le_iff₀ D0] at p
        have := mul_le_mul_of_nonneg_right (le_abs_self (t - t₀)) D0.le
        linarith [not_lt.mp a]
    have q := norm_sub_sq (𝕜 := ℂ) (carry sS.continuous d g t) (carry sS.continuous d g t₀)
    rw [o, carry_norm, carry_norm] at q
    simp only [map_zero, mul_zero, sub_zero] at q
    nlinarith [norm_nonneg (carry sS.continuous d g t - carry sS.continuous d g t₀)]

/-- **The constraint nearly holds** in some states of finite length, as nearly as one likes. -/
theorem null (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (sS : ContDiff ℝ 2 S) (ca : Carries P W S d) (e : Leaks j (flux P W) X V) (thin : Thin sS.continuous d X) {ε : ℝ} (ε0 : 0 < ε) : ∃ x : Dom V, ‖x‖ = 1 ∧ ‖Generate.gen V x‖ ≤ ε := by
  obtain ⟨w, ws, N0, sl⟩ := slow d (half_pos ε0)
  obtain ⟨T, B, T0, B0, fa⟩ := fades ca ws
  obtain ⟨T', K, K0, le⟩ := thin w ws
  obtain ⟨t, tT, tT', t1, tB⟩ : ∃ t, T ≤ t ∧ T' ≤ t ∧ 1 ≤ t ∧ (B + K) / (ε / 2 * ‖w‖) ≤ t := ⟨max (max T T') (max 1 ((B + K) / (ε / 2 * ‖w‖))), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have p0 : 0 < ε / 2 * ‖w‖ := by positivity
  have hB : (B + K) / t ^ 2 ≤ ε / 2 * ‖w‖ := by
    rw [div_le_iff₀ p0] at tB
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg p0.le (mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t - 1))]
  rw [add_div] at hB
  have hn := cost even sP cW sS ws (fa t tT)
  obtain ⟨x, hx, Hx⟩ := e.gen (f := carry sS.continuous d w t) (g := fluxed sP cW ⟨carry sS.continuous d w t, carry_smooth sS d ws t⟩) (carry_smooth sS d ws t) fun _ => rfl
  have nx : ‖x‖ = ‖w‖ := by rw [← (ins V).norm_map, hx, j.norm_map, carry_norm]
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, nx, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ N0.ne']
  · rw [map_smul, norm_smul, Hx, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ N0, mul_comm ‖w‖]
    refine (norm_add_le _ _).trans ?_
    rw [j.norm_map]
    linarith [le t tT']

end leak

/-! ### Sectors that act on one another -/

/-- **What leads from sector to sector.** The constraint takes the wave function `f` in the sector `b` also to `Z c b f` in the sector `c`, for every `c` in the finite set `near b`. For fields these are the sectors that one gets when an interaction makes or takes up quanta. -/
structure Weave (near : B → Finset B) (Z : B → B → (I → ℝ) → ℂ) : Prop where
  cont : ∀ c b, Continuous (Z c b)
  herm : ∀ c b x, conj (Z c b x) = Z b c x
  back : ∀ c b, c ∈ near b ↔ b ∈ near c

variable {near : B → Finset B} {Z : B → B → (I → ℝ) → ℂ} {j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J}

/-- What leads out of the sector `b`. -/
noncomputable def out (w : Weave near Z) (j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (b : B) (f : State (volume : Measure (I → ℝ))) : J := ∑ c ∈ near b, j c (mul (w.cont c b) f)

theorem thin [DecidableEq I] (w : Weave near Z) {S : (I → ℝ) → ℝ} (cS : Continuous S) {d : I → ℝ} {b : B} (dies : ∀ c ∈ near b, Dies (fun x => ‖Z c b x‖) d) : Thin cS d (out w j b) := fun g _ => by
  classical
  obtain ⟨r, r0, hr⟩ := far g
  have all : Dies (fun x => ∑ c ∈ near b, if c ∈ near b then ‖Z c b x‖ else 0) d := Dies.sum _ fun c => by
    by_cases h : c ∈ near b
    · simpa only [if_pos h] using dies c h
    · simp only [if_neg h]; exact fun r => ⟨0, 0, le_rfl, fun _ _ _ _ => by simp⟩
  obtain ⟨T, K, K0, le⟩ := all r
  refine ⟨max T 1, (near b).card * (K * ‖g‖), by positivity, fun t ht => ?_⟩
  have t1 : 0 < t := by linarith [(le_max_right T 1).trans ht]
  have each : ∀ c ∈ near b, ‖j c (mul (w.cont c b) (carry cS d g t))‖ ≤ K / t ^ 2 * ‖g‖ := fun c hc => by
    rw [(j c).norm_map, ← carry_norm cS d g t]
    refine mul_le _ _ (by positivity) fun x hx => ?_
    have q : ‖x - t • d‖ ≤ r := by
      by_contra h
      exact hx (by show g (x - t • d) * _ = 0; rw [image_eq_zero_of_notMem_tsupport (hr _ (not_le.mp h)), zero_mul])
    have a := le t ((le_max_left _ _).trans ht) (x - t • d) q
    rw [sub_add_cancel] at a
    have s := Finset.single_le_sum (f := fun c => if c ∈ near b then ‖Z c b x‖ else 0) (fun c hc => by dsimp only; rw [if_pos hc]; exact norm_nonneg _) hc
    simp only [if_pos hc] at s
    exact s.trans ((le_abs_self _).trans a)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_))
  rw [nsmul_eq_mul]; ring

section exists_
variable (w : Weave near Z) (A : B → smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ))) (σ : B → B)

/-- The constraint in all sectors together. -/
noncomputable def woven : (B →₀ smooth I) →ₗ[ℂ] (B →₀ State (volume : Measure (I → ℝ))) :=
  Finsupp.lsum ℂ fun b => Finsupp.lsingle b ∘ₗ A b + ∑ c ∈ near b, Finsupp.lsingle c ∘ₗ mul (w.cont c b) ∘ₗ (smooth I).subtype

theorem woven_single (b : B) (f : smooth I) : woven w A (Finsupp.single b f) = Finsupp.single b (A b f) + ∑ c ∈ near b, Finsupp.single c (mul (w.cont c b) f.1) := by
  unfold woven
  rw [Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply]; rfl

theorem join_woven (b : B) (f : smooth I) : join j (woven w A (Finsupp.single b f)) = j b (A b f) + out w j b f.1 := by
  rw [woven_single, map_add, map_sum, join_single]
  simp only [join_single]; rfl

theorem mul_swap (c b : B) (f g : State (volume : Measure (I → ℝ))) : ⟪mul (w.cont c b) f, g⟫_ℂ = ⟪f, mul (w.cont b c) g⟫_ℂ := by
  rw [inner_eq, inner_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show conj (Z c b x * f x) * g x = conj (f x) * (Z b c x * g x)
  rw [map_mul, w.herm]; ring

theorem out_inner (s : Split j) (b c : B) (f g : State (volume : Measure (I → ℝ))) [Decidable (c ∈ near b)] : ⟪out w j b f, j c g⟫_ℂ = if c ∈ near b then ⟪mul (w.cont c b) f, g⟫_ℂ else 0 := by
  classical
  unfold out
  rw [sum_inner, Finset.sum_congr rfl fun d _ => show ⟪j d (mul (w.cont d b) f), j c g⟫_ℂ = if d = c then ⟪mul (w.cont c b) f, g⟫_ℂ else 0 by
    split_ifs with h
    · subst h; rw [(j d).inner_map_map]
    · exact s.apart d c h _ _, Finset.sum_ite_eq']
  split_ifs <;> rfl

theorem woven_swap (s : Split j) (sym : ∀ b f g, ⟪A b f, g.1⟫_ℂ = ⟪f.1, A b g⟫_ℂ) (f g : B →₀ smooth I) : ⟪join j (woven w A f), join j (plain g)⟫_ℂ = ⟪join j (plain f), join j (woven w A g)⟫_ℂ := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => rw [map_add, map_add, inner_add_left, h, h', map_add, map_add, inner_add_left]
  | single b f =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' h h' => rw [map_add, map_add, inner_add_right, h, h', map_add, map_add, inner_add_right]
    | single c g =>
      rw [plain_single, plain_single, join_woven, join_woven, join_single, join_single, inner_add_left, inner_add_right, out_inner w s]
      have o : ⟪j b f.1, out w j c g.1⟫_ℂ = if c ∈ near b then ⟪mul (w.cont c b) f.1, g.1⟫_ℂ else 0 := by
        rw [← inner_conj_symm, out_inner w s]
        simp only [w.back c b]
        split_ifs
        · rw [mul_swap w, inner_conj_symm]
        · exact map_zero _
      rw [o]
      congr 1
      rcases eq_or_ne b c with rfl | n
      · rw [(j b).inner_map_map, (j b).inner_map_map, sym]
      · rw [s.apart b c n, s.apart b c n]

/-- The mirror image takes the sector `b` to the sector `σ b`. -/
noncomputable def turns : (B →₀ State (volume : Measure (I → ℝ))) →ₛₗ[starRingEnd ℂ] (B →₀ State (volume : Measure (I → ℝ))) := (Finsupp.lmapDomain _ ℂ σ).comp mirrors

theorem turns_single (b : B) (f : State (volume : Measure (I → ℝ))) : turns σ (Finsupp.single b f) = Finsupp.single (σ b) (mir I f) := by
  show Finsupp.mapDomain σ (mirrors (Finsupp.single b f)) = _
  rw [mirrors_single, Finsupp.mapDomain_single]

variable [CompleteSpace J]

/-- **There is an energy operator** for all sectors together, also when the constraint leads from one to another, with any number of sectors and any strength. It is enough that there is a mirror image, which takes the sector `b` to `σ b` and back. -/
theorem exists_woven (s : Split j) (sym : ∀ b f g, ⟪A b f, g.1⟫_ℂ = ⟪f.1, A b g⟫_ℂ) (σσ : ∀ b, σ (σ b) = b) (real : ∀ b (f : smooth I), A (σ b) ⟨mir I f.1, mirror_smooth f.2⟩ = mir I (A b f))
    (hn : ∀ b, near (σ b) = (near b).map ⟨σ, Function.LeftInverse.injective σσ⟩) (hZ : ∀ c b x, Z (σ c) (σ b) x = conj (Z c b x)) :
    ∃ V : ℝ → J →ₗᵢ[ℂ] J, Motion V ∧ ∀ b (f : smooth I), HasDerivAt (fun t => V t (j b f.1)) (-Complex.I • (j b (A b f) + out w j b f.1)) 0 := by
  have inj : Function.Injective σ := Function.LeftInverse.injective σσ
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_from (join_inj s) (join_dense s) (i := plain) (a := woven w A) (Finsupp.mapRange_injective _ (LinearMap.map_zero _) Subtype.val_injective) plain_fills (woven_swap w A s sym) (m := turns σ) (fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add f g h h' => simp only [map_add, h, h']
      | single b f => rw [turns_single, turns_single, σσ]; exact congrArg _ (Kasner.ext fun x => Complex.conj_conj _)) (fun f g => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f f' h h' => rw [map_add, map_add, inner_add_left, h, h', map_add, inner_add_right]
      | single b f =>
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add g g' h h' => rw [map_add, map_add, inner_add_right, h, h', map_add, inner_add_left]
        | single c g =>
          rw [turns_single, turns_single, join_single, join_single, join_single, join_single]
          rcases eq_or_ne b c with rfl | n
          · rw [(j _).inner_map_map, (j _).inner_map_map, inner_eq, inner_eq]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            show conj (conj (f x)) * conj (g x) = conj (g x) * f x
            rw [Complex.conj_conj, mul_comm]
          · rw [s.apart _ _ (inj.ne n), s.apart _ _ n.symm]) (c := fun f => Finsupp.mapDomain σ (mirrored f)) (fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero, Finsupp.mapDomain_zero]
      | add f g h h' => simp only [map_add, h, h', Finsupp.mapDomain_add]
      | single b f =>
        show turns σ (plain (Finsupp.single b f)) = plain (Finsupp.mapDomain σ (mirrored (Finsupp.single b f)))
        rw [plain_single, turns_single, mirrored_single, Finsupp.mapDomain_single, plain_single]) fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero, Finsupp.mapDomain_zero]
      | add f g h h' => simp only [map_add, h, h', Finsupp.mapDomain_add]
      | single b f =>
        show turns σ (woven w A (Finsupp.single b f)) = woven w A (Finsupp.mapDomain σ (mirrored (Finsupp.single b f)))
        rw [mirrored_single, Finsupp.mapDomain_single, woven_single, woven_single, map_add, map_sum, turns_single, real, hn, Finset.sum_map]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [turns_single]
        refine congrArg (Finsupp.single (σ c)) (Kasner.ext fun x => ?_)
        show conj (Z c b x * f.1 x) = Z (σ c) (σ b) x * conj (f.1 x)
        rw [hZ, map_mul]
  refine ⟨V, ⟨V0, Va, Vc⟩, fun b f => ?_⟩
  have := d (Finsupp.single b f)
  rwa [plain_single, join_woven, join_single] at this

end exists_

/-! ### A positive cosmological constant -/

section universe_
variable [DecidableEq I] [CompleteSpace J] {A L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ D : (I → ℝ) → ℝ}

omit [DecidableEq I] [CompleteSpace J] in
theorem energy_cont [DecidableEq I] (c : Universe A L p Λ P G₁ G₀ D) : Continuous (energy A Λ G₁ G₀ D) :=
  (((continuous_const.mul (continuous_finset_sum _ fun a _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))).add c.curve.continuous).add c.rest.continuous).add c.cont

/-- **One sector is enough, also when it leaks.** Let the energy operator do in one sector what the constraint of a universe with a positive cosmological constant says, and let what leads out of this sector die out as the universe grows. There are states that never change, and in each of them almost all questions about the whole universe tell time and law for ever, and they tell one time. -/
theorem one {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {X : State (volume : Measure (I → ℝ)) → J} (c : Universe A L p Λ P G₁ G₀ D) {V : ℝ → J →ₗᵢ[ℂ] J} (m : Motion V) (e : Leaks j (flux P (energy A Λ G₁ G₀ D)) X V)
    (thin : ∀ {S : (I → ℝ) → ℝ} (cS : Continuous S) (v : ℝ), 0 < v → Thin cS (v • up A) X) :
    (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m := by
  obtain ⟨a₀, h₀⟩ := c.some
  have s0 : 0 < Λ / (9 * p) := div_pos c.lam (by linarith [c.pos])
  have hs : Λ = 9 * p * √(Λ / (9 * p)) ^ 2 := by rw [Real.sq_sqrt s0.le]; field_simp [c.pos.ne']
  have v0 : 0 < 6 * p * √(Λ / (9 * p)) := mul_pos (by linarith [c.pos]) (Real.sqrt_pos.mpr s0)
  have d0 : (6 * p * √(Λ / (9 * p))) • up A ≠ 0 := fun e => by
    have := congrFun e a₀
    rw [Pi.smul_apply, up, if_pos h₀, smul_eq_mul, mul_one] at this
    exact v0.ne' this
  have ca := c.carries h₀ v0 rfl hs
  have sS := c.wave_smooth (a₀ := a₀) √(Λ / (9 * p)) (6 * p * √(Λ / (9 * p)))
  obtain ⟨ψ, ψ0, still⟩ := unchanging m.none m.add m.cont fun _ ε0 => null c.even c.factor (energy_cont c) sS ca e (thin sS.continuous _ v0) ε0
  obtain ⟨x, hx⟩ := away c.even c.factor (energy_cont c) sS d0 ca m e (thin sS.continuous _ v0) still
  exact ⟨⟨ψ, ψ0, still⟩, m.clocks hx⟩

/-- **Time with infinitely many sectors that act on one another.** All sectors have the factors `P` of the momenta, and the sector `b` has any energy `W b`. The constraint also leads from sector to sector, by `Z`. There is a mirror image that takes the sector `b` to `σ b`. Let one sector `b₀` be a universe with a positive cosmological constant, and let what leads out of it die out as the universe grows.
    There is an energy operator. Whichever one takes, there are states that never change, and in each of them almost all questions tell time and law for ever, and they tell one time. -/
theorem emerges (s : Split j) (w : Weave near Z) {W : B → (I → ℝ) → ℝ} (cW : ∀ b, Continuous (W b)) {σ : B → B} (σσ : ∀ b, σ (σ b) = b) (hW : ∀ b, W (σ b) = W b)
    (hn : ∀ b, near (σ b) = (near b).map ⟨σ, Function.LeftInverse.injective σσ⟩) (hZ : ∀ c b x, Z (σ c) (σ b) x = conj (Z c b x))
    {b₀ : B} (c : Universe A L p Λ P G₁ G₀ D) (h₀ : W b₀ = energy A Λ G₁ G₀ D) (dies : ∀ c ∈ near b₀, Dies (fun x => ‖Z c b₀ x‖) (up A)) :
    (∃ V, Motion V ∧ ∀ b, Leaks (j b) (flux P (W b)) (out w j b) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ b, Leaks (j b) (flux P (W b)) (out w j b) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m := by
  refine ⟨?_, fun V m e => one c m (h₀ ▸ e b₀) fun cS v v0 => thin w cS fun c hc => faster (dies c hc) v0⟩
  obtain ⟨V, m, d⟩ := exists_woven w (fun b => fluxed c.factor (cW b)) σ s (fun b => fluxed_swap c.even c.factor (cW b)) σσ (fun b f => Kasner.ext fun x => by
    show flux P (W (σ b)) (fun x => conj (f.1 x)) x = conj (flux P (W b) f.1 x)
    rw [hW]; exact flux_mirror f.1 x) hn hZ
  refine ⟨V, m, fun b f g fs hg => ?_⟩
  have := d b ⟨f, fs⟩
  rwa [show fluxed c.factor (cW b) ⟨f, fs⟩ = g from Kasner.ext fun x => (hg x).symm] at this

/-! ### Laws without a mirror image -/

/-- Two copies of the sectors. In the second one the laws are turned round. -/
def nears (near : B → Finset B) : B ⊕ B → Finset (B ⊕ B)
  | Sum.inl b => (near b).map Function.Embedding.inl
  | Sum.inr b => (near b).map Function.Embedding.inr

def turned (Z : B → B → (I → ℝ) → ℂ) : B ⊕ B → B ⊕ B → (I → ℝ) → ℂ
  | Sum.inl c, Sum.inl b => Z c b
  | Sum.inr c, Sum.inr b => fun x => conj (Z c b x)
  | _, _ => fun _ => 0

omit [Fintype I] [DecidableEq I] in
theorem weaves (w : Weave near Z) : Weave (nears near) (turned Z) where
  cont c b := by
    rcases c with c | c <;> rcases b with b | b
    · exact w.cont c b
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_conj.comp (w.cont c b)
  herm c b x := by
    rcases c with c | c <;> rcases b with b | b
    · exact w.herm c b x
    · exact map_zero _
    · exact map_zero _
    · exact congrArg conj (w.herm c b x)
  back c b := by
    rcases c with c | c <;> rcases b with b | b <;> simp [nears, w.back c b]

/-- **The same without any mirror image**, if there is room for a second copy with the laws turned round. The constraint does not lead from one copy to the other. This covers electrons, which get a minus sign when time is reversed twice, and laws like those of nature, that differ from their mirror image. -/
theorem wider {j : B ⊕ B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} (s : Split j) (w : Weave near Z) {W : B → (I → ℝ) → ℝ} (cW : ∀ b, Continuous (W b))
    {b₀ : B} (c : Universe A L p Λ P G₁ G₀ D) (h₀ : W b₀ = energy A Λ G₁ G₀ D) (dies : ∀ c ∈ near b₀, Dies (fun x => ‖Z c b₀ x‖) (up A)) :
    (∃ V, Motion V ∧ ∀ b, Leaks (j (Sum.inl b)) (flux P (W b)) (out w (fun b => j (Sum.inl b)) b) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ b, Leaks (j (Sum.inl b)) (flux P (W b)) (out w (fun b => j (Sum.inl b)) b) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m := by
  refine ⟨?_, fun V m e => one c m (h₀ ▸ e b₀) fun cS v v0 => thin w cS fun c hc => faster (dies c hc) v0⟩
  obtain ⟨⟨V, m, e⟩, -⟩ := emerges s (weaves w) (W := Sum.elim W W) (fun b => by rcases b with b | b <;> exact cW b) (σ := Sum.swap) Sum.swap_swap (fun b => by rcases b with b | b <;> rfl)
    (fun b => by
      rcases b with b | b
      · ext c; rcases c with c | c <;> simp [nears]
      · ext c; rcases c with c | c <;> simp [nears])
    (fun c b x => by
      rcases c with c | c <;> rcases b with b | b
      · rfl
      · exact (map_zero _).symm
      · exact (map_zero _).symm
      · exact (Complex.conj_conj _).symm) (b₀ := Sum.inl b₀) c h₀ (fun c hc => by
      rcases c with c | c
      · exact dies c (by simpa [nears] using hc)
      · simp [nears] at hc)
  refine ⟨V, m, fun b f g fs hg => ?_⟩
  have := e (Sum.inl b) f g fs hg
  rwa [show out (weaves w) j (Sum.inl b) f = out w (fun b => j (Sum.inl b)) b f from by
    unfold out
    rw [show nears near (Sum.inl b) = (near b).map Function.Embedding.inl from rfl, Finset.sum_map]; rfl] at this

end universe_

/-! ### Light and charged matter -/

/-- What leads from sector to sector, for interactions whose strength is a number without a unit, such as the electric charge: numbers `z c b`, divided by the size of the universe. -/
noncomputable def charge (z : B → B → ℂ) (c b : B) (y : Fin 2 → ℝ) : ℂ := (Real.exp (-y 0) : ℂ) * z c b

theorem charge_dies (z : B → B → ℂ) (c b : B) : Dies (fun y => ‖charge z c b y‖) (up ({0} : Finset (Fin 2))) := by
  refine (Scales.grows (m := -1) (fun y s => ?_) (by unfold charge; fun_prop)).dies (by norm_num)
  simp only [charge, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Pi.add_apply, Pi.smul_apply, up, Finset.mem_singleton, if_true, smul_eq_mul, mul_one]
  rw [neg_add, Real.exp_add, neg_one_mul]; ring

/-- **Time with light and charged matter as quantum fields that act on each other.** The universe expands evenly, may be closed, and has a positive cosmological constant and a field without mass. A sector `b` says how many quanta there are in each wave of light, of which there are infinitely many, and in each state of motion of the charged matter. `M b` is the energy of their masses, which may depend on the field without mass, and `E b`, divided by the size, is the energy of their motion. The interaction makes and takes up quanta, with the amplitudes `z c b` divided by the size. They may be as large as one likes. From each sector it leads to finitely many others at a time.
    There is an energy operator. Whichever one takes, there are states that never change, and in each of them almost all questions tell time and law for ever, and they tell one time. -/
theorem fields [Nonempty B] [CompleteSpace J] {j : B → State (volume : Measure (Fin 2 → ℝ)) →ₗᵢ[ℂ] J} (s : Split j) {Λ : ℝ} (lam : 0 < Λ) (κ : ℝ) {M : B → ℝ → ℝ} (sM : ∀ b, ContDiff ℝ 2 (M b)) (E : B → ℝ) {near : B → Finset B} {z : B → B → ℂ} (w : Weave near (charge z)) (real : ∀ c b, conj (z c b) = z c b) :
    let rule := fun b => flux factor (energy {0} Λ (fun y => κ * Real.exp (y 0)) (fun y => M b (y 1)) fun y => Real.exp (-y 0) * E b)
    (∃ V, Motion V ∧ ∀ b, Leaks (j b) (rule b) (out w j b) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ b, Leaks (j b) (rule b) (out w j b) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m :=
  emerges s w (fun b => energy_cont (whole lam κ (sM b) (E b))) (σ := id) (fun _ => rfl) (fun _ => rfl) (fun b => by ext; simp) (fun c b x => by
    show charge z c b x = conj (charge z c b x)
    rw [charge, map_mul, real, Complex.conj_ofReal]) (whole lam κ (sM (Classical.arbitrary B)) (E _)) rfl fun c _ => charge_dies z c _

/-- **The same for any amplitudes**, without a mirror image, if there is room for a second copy with the laws turned round. -/
theorem charged [Nonempty B] [CompleteSpace J] {j : B ⊕ B → State (volume : Measure (Fin 2 → ℝ)) →ₗᵢ[ℂ] J} (s : Split j) {Λ : ℝ} (lam : 0 < Λ) (κ : ℝ) {M : B → ℝ → ℝ} (sM : ∀ b, ContDiff ℝ 2 (M b)) (E : B → ℝ) {near : B → Finset B} {z : B → B → ℂ} (w : Weave near (charge z)) :
    let rule := fun b => flux factor (energy {0} Λ (fun y => κ * Real.exp (y 0)) (fun y => M b (y 1)) fun y => Real.exp (-y 0) * E b)
    let mine := fun b => j (Sum.inl b)
    (∃ V, Motion V ∧ ∀ b, Leaks (mine b) (rule b) (out w mine b) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ b, Leaks (mine b) (rule b) (out w mine b) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m :=
  wider s w (fun b => energy_cont (whole lam κ (sM b) (E b))) (whole lam κ (sM (Classical.arbitrary B)) (E _)) rfl fun c _ => charge_dies z c _

#print axioms exists_woven
#print axioms one
#print axioms emerges
#print axioms wider
#print axioms fields
#print axioms charged
end Coupled
