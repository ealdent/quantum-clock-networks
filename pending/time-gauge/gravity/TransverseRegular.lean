import TransverseAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# A three-dimensional example with continuous transverse momentum

Start with any nontrivial affine pair. Tensor it with ordinary translations
of a two-dimensional wave packet by taking the closed span of its translates
in the vector-valued L² space. No translation-fixed vector survives. Averaging
the transverse overlap still gives a joint solution on a dense test domain.
-/

namespace Transverse.Regular
open Filter Stretched MeasureTheory Lengths
open scoped InnerProductSpace Topology ENNReal

abbrev H := Fin 2 → ℝ
abbrev E := ℝ × H
abbrev K (J : Type*) [NormedAddCommGroup J] := Lp J 2 (volume : Measure H)

def axis : E := (1, 0)
def rate : E →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ H
def side : H →+ E := AddMonoidHom.inr ℝ H

theorem plane : Plane side rate where
  flat _ := rfl
  full x hx := ⟨x.2, Prod.ext hx.symm rfl⟩

theorem infinite : ¬ IsFiniteMeasure (volume : Measure H) := fun h =>
  h.measure_univ_lt_top.ne (measure_univ_of_isAddLeftInvariant _)

/-! ### One compactly supported profile and its overlap -/

noncomputable def profile (x : H) : ℝ := max (1 - ‖x‖) 0

theorem profile_cont : Continuous profile := by unfold profile; fun_prop

theorem outside {x : H} (h : 1 ≤ ‖x‖) : profile x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

noncomputable def kernel (a : H) : ℝ := ∫ x, profile x * profile (x + a)

theorem kernel_cont : Continuous kernel := by
  have eq : kernel = fun a => ∫ x in Metric.closedBall (0 : H) 1,
      profile x * profile (x + a) := funext fun _ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [outside hx.le, zero_mul]).symm
  rw [eq]
  exact continuous_parametric_integral_of_continuous
    ((profile_cont.comp continuous_snd).mul (profile_cont.comp (continuous_snd.add continuous_fst)))
    (isCompact_closedBall _ _)

theorem kernel_support : HasCompactSupport kernel := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : H) 2)
  intro a ha
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at ha
  have zero : ∀ x, profile x * profile (x + a) = 0 := fun x => by
    rcases le_total 1 ‖x‖ with hx | hx
    · rw [outside hx, zero_mul]
    have h := norm_sub_le (x + a) x
    rw [add_sub_cancel_left] at h
    rw [outside (show 1 ≤ ‖x + a‖ by linarith), mul_zero]
  simp [kernel, zero]

theorem kernel_nonneg (a : H) : 0 ≤ kernel a := integral_nonneg fun _ =>
  mul_nonneg (le_max_right _ _) (le_max_right _ _)

theorem kernel_pos : 0 < kernel 0 := by
  have co : Continuous (fun x => profile x * profile (x + 0)) := by simpa using profile_cont.mul profile_cont
  refine co.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_
    (fun _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)) (x := 0) (by simp [profile])
  refine HasCompactSupport.intro (isCompact_closedBall (0 : H) 1) fun x hx => ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [outside hx.le, zero_mul]

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- A packet at transverse displacement `a` with internal vector `z`. -/
theorem packet_mem (a : H) (z : J) :
    MemLp (fun x => (profile (x + a) : ℂ) • z) 2 volume := by
  apply Continuous.memLp_of_hasCompactSupport
  · exact (Complex.continuous_ofReal.comp (profile_cont.comp (continuous_id.add continuous_const))).smul continuous_const
  apply HasCompactSupport.intro (isCompact_closedBall (-a) 1)
  intro x hx
  simp only [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le] at hx
  rw [outside hx.le, Complex.ofReal_zero, zero_smul]

noncomputable def packet (a : H) (z : J) : K J := (packet_mem a z).toLp _

theorem packet_ae (a : H) (z : J) :
    ∀ᵐ x ∂volume, packet a z x = (profile (x + a) : ℂ) • z := (packet_mem a z).coeFn_toLp

theorem packet_inner (a b : H) (z w : J) :
    ⟪packet a z, packet b w⟫_ℂ = (kernel (b - a) : ℂ) * ⟪z,w⟫_ℂ := by
  rw [L2.inner_def, kernel, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add_right_eq_self (fun x => ((profile x * profile (x + (b - a)) : ℝ) : ℂ) * ⟪z,w⟫_ℂ) a]
  refine integral_congr_ae ?_
  filter_upwards [packet_ae a z, packet_ae b w] with x ha hb
  rw [ha, hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    show x + a + (b - a) = x + b by abel, Complex.ofReal_mul, mul_assoc]

theorem packet_nonzero (a : H) {z : J} (nz : z ≠ 0) : packet a z ≠ 0 := by
  intro e
  have eq := (inner_self_eq_zero (𝕜 := ℂ)).mpr e
  rw [packet_inner, sub_self] at eq
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr kernel_pos.ne') (inner_self_eq_zero.not.mpr nz) eq

theorem packet_cont : Continuous (fun p : H × J => packet p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : Continuous fun q : H × J => ‖packet q.1 q.2 - packet p.1 p.2‖ ^ 2 := by
    simp only [@norm_sub_sq ℂ, ← inner_self_eq_norm_sq (𝕜 := ℂ), packet_inner]
    change Continuous fun q : H × J =>
      ((kernel (q.1 - q.1) : ℂ) * ⟪q.2, q.2⟫_ℂ).re -
      2 * ((kernel (p.1 - q.1) : ℂ) * ⟪q.2, p.2⟫_ℂ).re +
      ((kernel (p.1 - p.1) : ℂ) * ⟪p.2, p.2⟫_ℂ).re
    have := kernel_cont
    fun_prop
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa using (h.tendsto p).sqrt

noncomputable def packetMap (a : H) : J →L[ℂ] K J where
  toFun z := packet a z
  map_add' z w := by
    refine Lp.ext ?_
    filter_upwards [packet_ae a (z + w), packet_ae a z, packet_ae a w,
      Lp.coeFn_add (packet a z) (packet a w)] with x hx hy hz he
    rw [hx, he, Pi.add_apply, hy, hz, smul_add]
  map_smul' c z := by
    refine Lp.ext ?_
    filter_upwards [packet_ae a (c • z), packet_ae a z, Lp.coeFn_smul c (packet a z)] with x hx hy he
    rw [hx, RingHom.id_apply, he, Pi.smul_apply, hy, smul_comm]
  cont := by
    exact (packet_cont (J := J)).comp (f := fun z : J => (a, z)) (by fun_prop)

/-! ### The two actions, spatial shifts and internal motions -/

noncomputable def internal (W : J →ₗᵢ[ℂ] J) : K J →ₗᵢ[ℂ] K J where
  toLinearMap := W.toContinuousLinearMap.compLpₗ 2 volume
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [W.toContinuousLinearMap.coeFn_compLp f] with x hx
    exact (congrArg norm hx).trans (W.norm_map _)

noncomputable def act (a : H) (W : J →ₗᵢ[ℂ] J) : K J →ₗᵢ[ℂ] K J :=
  (internal W).comp (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + a)
    (measurePreserving_add_right volume a))

theorem act_ae (a : H) (W : J →ₗᵢ[ℂ] J) (f : K J) :
    ∀ᵐ x ∂volume, act a W f x = W (f (x + a)) := by
  let q := measurePreserving_add_right volume a
  filter_upwards [W.toContinuousLinearMap.coeFn_compLp (Lp.compMeasurePreserving _ q f),
    Lp.coeFn_compMeasurePreserving f q] with x h g
  exact h.trans (congrArg W g)

theorem act_packet (a : H) (W : J →ₗᵢ[ℂ] J) (b : H) (z : J) :
    act a W (packet b z) = packet (a + b) (W z) := by
  refine Lp.ext ?_
  filter_upwards [act_ae a W (packet b z), packet_ae (a + b) (W z),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (packet_ae b z)] with x h g f
  rw [h, f, map_smul, add_assoc, g]

theorem act_twice (a b : H) (W R : J →ₗᵢ[ℂ] J) (f : K J) :
    ∀ᵐ x ∂volume, act a W (act b R f) x = W (R (f (x + (a + b)))) := by
  filter_upwards [act_ae a W (act b R f),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (act_ae b R f)] with x h g
  rw [h, g, add_assoc]

/-! ### Stay in the closed span of the packets -/

def sums (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℂ J] : Submodule ℂ (K J) :=
  Submodule.span ℂ (Set.range (fun p : H × J => packet p.1 p.2))

def room (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℂ J] : Submodule ℂ (K J) :=
  (sums J).topologicalClosure

instance [CompleteSpace J] : CompleteSpace (room J) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem in_sums (a : H) (z : J) : packet a z ∈ sums J :=
  Submodule.subset_span ⟨(a, z), rfl⟩

noncomputable def put (a : H) : J →L[ℂ] room J :=
  (packetMap a).codRestrict (room J) fun z => Submodule.le_topologicalClosure _ (in_sums a z)

theorem stays (a : H) (W : J →ₗᵢ[ℂ] J) {f : K J} (hf : f ∈ room J) :
    act a W f ∈ room J := by
  have h : sums J ≤ (sums J).comap (act a W).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨b, z⟩, rfl⟩
    show act a W (packet b z) ∈ sums J
    rw [act_packet]
    exact in_sums _ _
  have on : Set.MapsTo (act a W) (sums J : Set (K J)) (sums J : Set (K J)) := fun _ e => h e
  exact on.closure (act a W).continuous hf

noncomputable def run (a : H) (W : J →ₗᵢ[ℂ] J) : room J →ₗᵢ[ℂ] room J where
  toFun f := ⟨act a W f, stays a W f.2⟩
  map_add' _ _ := Subtype.ext (map_add (act a W) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (act a W) _ _)
  norm_map' f := (act a W).norm_map f

theorem run_put (a : H) (W : J →ₗᵢ[ℂ] J) (b : H) (z : J) :
    run a W (put b z) = put (a + b) (W z) := Subtype.ext (act_packet a W b z)

/-- Isometries and approximation extend continuity from finite sums to
their closure. No continuity hypothesis is imposed on general L² vectors. -/
theorem run_cont {X : Type*} [MetricSpace X] {a : X → H} (ca : Continuous a)
    {W : X → J →ₗᵢ[ℂ] J} (cw : ∀ z, Continuous fun t => W t z) (f : room J) :
    Continuous fun t => run (a t) (W t) f := by
  have c : ∀ g ∈ sums J, Continuous fun t => act (a t) (W t) g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨b, z⟩, rfl⟩ := hy
      simp only [act_packet]
      exact (packet_cont (J := J)).comp
        (f := fun t => (a t + b, W t z)) ((ca.add continuous_const).prodMk (cw z))
    | zero => simp only [map_zero]; exact continuous_const
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul r x _ hx => simp only [map_smul]; exact hx.const_smul r
  have full : Continuous fun t => act (a t) (W t) (f : K J) := by
    rw [Metric.continuous_iff]
    intro t ε hε
    have hf : (f : K J) ∈ closure (sums J : Set (K J)) := f.2
    obtain ⟨g, hg, near⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
    obtain ⟨δ, hδ, small⟩ := Metric.continuous_iff.mp (c g hg) t (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    let R := fun t => act (a t) (W t)
    refine (dist_triangle4 _ (R s g) (R t g) _).trans_lt ?_
    rw [LinearIsometry.dist_map, LinearIsometry.dist_map, dist_comm g (f : K J)]
    linarith [small s hs]
  exact full.subtype_mk _

variable {U V : ℝ → J →ₗᵢ[ℂ] J}

noncomputable def shifts (U : ℝ → J →ₗᵢ[ℂ] J) (x : E) := run x.2 (U x.1)
noncomputable def energy (V : ℝ → J →ₗᵢ[ℂ] J) (s : ℝ) := run 0 (V s)

theorem run_zero (m : Motion V) (f : room J) : run 0 (V 0) f = f := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [act_ae 0 (V 0) (f : K J)] with x h
  exact h.trans (by rw [add_zero, m.none])

theorem run_add (m : Motion V) (a b : H) (s t : ℝ) (f : room J) :
    run (a + b) (V (s + t)) f = run a (V s) (run b (V t) f) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [act_ae (a + b) (V (s + t)) (f : K J), act_twice a b (V s) (V t) (f : K J)]
    with x h g
  exact h.trans ((m.add _ _ _).trans g.symm)

/-- An explicit representation of the energy motion and all three
translations. Its transverse part is the ordinary translation action. -/
theorem laws (h : Stretches U V 1) : Shifts (J := room J) (shifts U) (energy V) rate where
  add x y f := run_add h.first x.2 y.2 x.1 y.1 f
  line x :=
    { none := fun f => by unfold along; rw [zero_smul]; exact run_zero h.first f
      add := fun s t f => by
        unfold along; rw [add_smul]
        exact run_add h.first _ _ _ _ f
      cont := fun f => run_cont (J := J) (a := fun t : ℝ => t • x.2) (by fun_prop)
        (W := fun t : ℝ => U (t * x.1)) (fun z => (h.first.cont z).comp (by fun_prop)) f }
  energy :=
    { none := run_zero h.second
      add := fun s t f => by simpa [energy] using run_add h.second 0 0 s t f
      cont := fun f => run_cont (J := J) (a := fun _ : ℝ => (0 : H)) continuous_const h.second.cont f }
  scale x s f := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [act_twice x.2 0 (U x.1) (V s) (f : K J),
      act_twice 0 x.2 (V (Real.exp (rate x) * s)) (U x.1) (f : K J)] with y a b
    rw [add_zero, h.stretch, one_mul] at a
    rw [zero_add] at b
    exact a.trans b.symm

/-- Every finite sum has integrable overlaps against each packet. -/
theorem translated_integrable (m : Motion U) (b : H) (z : J) :
    ∀ g ∈ sums J, Integrable fun a => ⟪packet b z, act a (U 0) g⟫_ℂ := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨s, w⟩, rfl⟩ := hy
    simp only [act_packet, m.none, packet_inner, add_sub_assoc]
    have i : Integrable kernel := kernel_cont.integrable_of_hasCompactSupport kernel_support
    exact ((i.comp_add_right (s - b)).ofReal).mul_const _
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, inner_add_right]; exact hx.add hy
  | smul r x _ hx =>
    simp only [map_smul, inner_smul_right]; exact hx.const_mul _

/-- **No normalizable zero-transverse-momentum mode.** The fixed space is
zero, since a nonzero constant overlap cannot decay over the whole plane. -/
theorem no_neutral (m : Motion U) :
    neutral (J := room J) (shifts U) rate = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf => ?_
  have fixed : ∀ a : H, act a (U 0) (f : K J) = f :=
    fun a => congrArg Subtype.val (hf (side a) rfl)
  have cl : (f : K J) ∈ (LinearMap.range (sums J).subtype).topologicalClosure := by
    rw [Submodule.range_subtype]
    exact f.2
  have orth : ∀ (a : H) (z : J), ⟪(f : K J), packet a z⟫_ℂ = 0 := fun a z =>
    orthogonal_of_infinite (W := fun b => act b (U 0)) infinite cl fixed
      (fun d => translated_integrable m a z d d.2)
  have all : ∀ y ∈ sums J, ⟪(f : K J), y⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨⟨a, z⟩, rfl⟩ := h; exact orth a z
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_right, hx, mul_zero]
  have e : ⟪(f : K J), (f : K J)⟫_ℂ = 0 := closure_minimal
    (s := (sums J : Set (K J))) (t := {y | ⟪(f : K J), y⟫_ℂ = 0})
    (fun y h => all y h) (isClosed_eq (by fun_prop) continuous_const) f.2
  exact Subtype.ext (inner_self_eq_zero.mp e)

/-- For every nonzero internal vector the transverse matrix coefficient of
its packet has strictly positive integral. -/
theorem packet_integral (h : Stretches U V 1) {z : J} (nz : z ≠ 0) :
    (∫ a, ⟪put 0 z, shifts U (side a) (put 0 z)⟫_ℂ) ≠ 0 := by
  have nz' : put 0 z ≠ 0 := fun q => packet_nonzero 0 nz (congrArg Subtype.val q)
  apply overlap_positive (laws h) side nz'
  · exact run_cont (J := J) (a := id) continuous_id (W := fun _ : H => U 0)
      (fun _ => continuous_const) _
  · exact translated_integrable h.first 0 z _ (in_sums 0 z)
  · intro a
    change 0 ≤ (⟪packet 0 z, act a (U 0) (packet 0 z)⟫_ℂ).re
    rw [act_packet, h.first.none, packet_inner, inner_self_eq_norm_sq_to_K, add_zero, sub_zero]
    change 0 ≤ ((kernel a : ℂ) * (‖z‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (kernel_nonneg _) (sq_nonneg _)

variable [CompleteSpace J]

/-- Every translated packet of an internal solution belongs to the
single-axis solution range of the extended model. -/
theorem put_limit (h : Stretches U V 1) (a : H) (d : Clear U h.second) :
    ∃ hd : put a (d : J) ∈ Clear (along (J := room J) (shifts U) axis) (laws h).energy,
      left (along (J := room J) (shifts U) axis) (laws h).energy ⟨_, hd⟩ =
        put a (left U h.second d) := by
  have u : ∀ t z, put a (U t z) = along (J := room J) (shifts U) axis t (put a z) := fun t z => by
    change put a (U t z) = run (t • (0 : H)) (U (t * 1)) (put a z)
    rw [run_put, smul_zero, zero_add, mul_one]
  have w : ∀ s z, put a (V s z) = energy V s (put a z) := fun s z => by
    unfold energy; rw [run_put, zero_add]
  exact transfer (J := room J) (A := J) (U := along (J := room J) (shifts U) axis)
    (laws h).energy h.second (put a) u w d

set_option maxHeartbeats 650000 in
/-- The packet map intertwines both motions along the axis. Therefore the
old nonzero limit gives a packet in the new solution space, with the
integrable and noncancelling self-overlap required for averaging. -/
theorem witness (h : Stretches U V 1) (moves : ∃ s z, V s z ≠ z) :
    let η := left (along (J := room J) (shifts U) axis) (laws h).energy
    ∃ d, (∫ a, ⟪η d, shifts U (side a) (η d)⟫_ℂ) ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, left U h.second d ≠ 0 := by
    by_contra! all
    exact left_some h moves (LinearMap.ext all)
  obtain ⟨hy, ey⟩ := put_limit h 0 d
  dsimp only
  exact ⟨⟨_, hy⟩, by rw [ey]; exact packet_integral h hd⟩

/-- **The two criteria give different answers in the same model.** There
is no joint state bounded in the single-axis physical norm. Nevertheless
a nonzero joint solution exists on a dense invariant subspace, and it
obeys the same clock theorem there. -/
theorem separation (h : Stretches U V 1) (moves : ∃ s z, V s z ≠ z) :
    Separation (laws h) axis side volume := by
  obtain ⟨d, nz⟩ := witness h moves
  exact separation_of_overlap (laws h) (show rate axis = 1 from rfl) plane infinite
    (no_neutral h.first) d nz

#print axioms laws
#print axioms no_neutral
#print axioms packet_integral
#print axioms put_limit
#print axioms witness
#print axioms separation

end Transverse.Regular
