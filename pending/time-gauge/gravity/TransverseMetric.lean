import TransverseRegular
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# A positive physical inner product after all three translations

For the regular model, the transverse group integral on finite sums of
packets is a positive constant times the original inner product of the
sums of the internal vectors. Consequently the quotient by zero lengths
recovers the original single-axis solution range, with its metric after
normalization. No measurement of a sharp momentum in an L² vector is used.
-/
namespace Transverse.Metric
open MeasureTheory Stretched Generate Lengths
open scoped InnerProductSpace Topology

variable {A J : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {H : Type*} [MeasurableSpace H] {μ : Measure H} {W : H → A →ₗᵢ[ℂ] A} {c : ℝ}

/-- A pair `(x,z)` encodes an old solution vector and its proposed
reduction. The averaged inner product tests the proposed map. -/
def Pairing (μ : Measure H) (W : H → A →ₗᵢ[ℂ] A) (c : ℝ) (p q : A × J) : Prop :=
  Integrable (fun a => ⟪p.1, W a q.1⟫_ℂ) μ ∧
    (∫ a, ⟪p.1, W a q.1⟫_ℂ ∂μ) = (c : ℂ) * ⟪p.2, q.2⟫_ℂ

/-- Sesquilinearity extends the integral formula to the span. -/
theorem on_span {Q : Set (A × J)}
    (gen : ∀ p ∈ Q, ∀ q ∈ Q, Pairing μ W c p q) :
    ∀ p ∈ Submodule.span ℂ Q, ∀ q ∈ Submodule.span ℂ Q, Pairing μ W c p q := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq => exact gen _ hp _ hq
    | zero => simp [Pairing]
    | add q r _ _ hq hr =>
      simp only [Pairing, Prod.fst_add, Prod.snd_add, map_add, inner_add_right]
      exact ⟨hq.1.add hr.1, by rw [integral_add hq.1 hr.1, hq.2, hr.2, mul_add]⟩
    | smul t q _ hq =>
      simp only [Pairing, Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_right]
      exact ⟨hq.1.const_mul t, by rw [integral_const_mul, hq.2]; ring⟩
  | zero => intros; simp [Pairing]
  | add p r _ _ hp hr =>
    intro q hq
    obtain ⟨ip, ep⟩ := hp q hq
    obtain ⟨ir, er⟩ := hr q hq
    simp only [Pairing, Prod.fst_add, Prod.snd_add, inner_add_left]
    exact ⟨ip.add ir, by rw [integral_add ip ir, ep, er, mul_add]⟩
  | smul t p _ hp =>
    intro q hq
    obtain ⟨ip, ep⟩ := hp q hq
    simp only [Pairing, Prod.smul_fst, Prod.smul_snd, inner_smul_left]
    exact ⟨ip.const_mul _, by rw [integral_const_mul, ep]; ring⟩

theorem stable_on_span {Q : Set (A × J)} (L : A →ₗᵢ[ℂ] A)
    (gen : ∀ p ∈ Q, (L p.1, p.2) ∈ Q) :
    ∀ p ∈ Submodule.span ℂ Q, (L p.1, p.2) ∈ Submodule.span ℂ Q := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp => exact Submodule.subset_span (gen _ hp)
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, map_zero]
    exact (Submodule.span ℂ Q).zero_mem
  | add p q _ _ hp hq =>
    rw [Prod.fst_add, Prod.snd_add, map_add]
    exact (Submodule.span ℂ Q).add_mem hp hq
  | smul r p _ hp =>
    rw [Prod.smul_fst, Prod.smul_snd, map_smul]
    exact (Submodule.span ℂ Q).smul_mem r hp

variable {G : Submodule ℂ (A × J)} {D : Submodule ℂ A} {η : D →ₗ[ℂ] A}

/-- Single-valuedness follows from the integral formula on the diagonal. -/
theorem unique (pos : 0 < c) (gram : ∀ p ∈ G, ∀ q ∈ G, Pairing μ W c p q)
    {x : A} {z w : J} (hz : (x, z) ∈ G) (hw : (x, w) ∈ G) : z = w := by
  have d := G.sub_mem hz hw
  have eq := (gram _ d _ d).2
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, map_zero, inner_zero_left, integral_zero] at eq
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr pos.ne')))

/-- Pull the graph back along the original solution map. -/
def domain (G : Submodule ℂ (A × J)) (η : D →ₗ[ℂ] A) : Submodule ℂ A where
  carrier := {x | ∃ h : x ∈ D, ∃ z, (η ⟨x, h⟩, z) ∈ G}
  zero_mem' := ⟨D.zero_mem, 0, by change (η 0, 0) ∈ G; rw [map_zero]; exact G.zero_mem⟩
  add_mem' := fun ⟨hx, z, hz⟩ ⟨hy, w, hw⟩ => ⟨D.add_mem hx hy, z + w, by
    change (η (⟨_, hx⟩ + ⟨_, hy⟩), z + w) ∈ G
    rw [map_add]; exact G.add_mem hz hw⟩
  smul_mem' r _ := fun ⟨hx, z, hz⟩ => ⟨D.smul_mem r hx, r • z, by
    change (η (r • ⟨_, hx⟩), r • z) ∈ G
    rw [map_smul]; exact G.smul_mem r hz⟩

def includeTest (G : Submodule ℂ (A × J)) (η : D →ₗ[ℂ] A) : domain G η →ₗ[ℂ] D :=
  Submodule.inclusion (fun _ h => h.choose)

noncomputable def reduce (η : D →ₗ[ℂ] A) (pos : 0 < c)
    (gram : ∀ p ∈ G, ∀ q ∈ G, Pairing μ W c p q) : domain G η →ₗ[ℂ] J where
  toFun d := d.2.choose_spec.choose
  map_add' x y := by
    apply unique pos gram (x + y).2.choose_spec.choose_spec
    change (η (includeTest G η x + includeTest G η y), _) ∈ G
    rw [map_add]; exact G.add_mem x.2.choose_spec.choose_spec y.2.choose_spec.choose_spec
  map_smul' r x := by
    apply unique pos gram (r • x).2.choose_spec.choose_spec
    change (η (r • includeTest G η x), _) ∈ G
    rw [map_smul]; exact G.smul_mem r x.2.choose_spec.choose_spec

theorem graph (η : D →ₗ[ℂ] A) (pos : 0 < c)
    (gram : ∀ p ∈ G, ∀ q ∈ G, Pairing μ W c p q) (d : domain G η) :
    (η (includeTest G η d), reduce η pos gram d) ∈ G := d.2.choose_spec.choose_spec

theorem lift (η : D →ₗ[ℂ] A) (pos : 0 < c)
    (gram : ∀ p ∈ G, ∀ q ∈ G, Pairing μ W c p q) (x : D) {z : J}
    (h : (η x, z) ∈ G) :
    ∃ h' : (x : A) ∈ domain G η, reduce η pos gram ⟨_, h'⟩ = z :=
  ⟨⟨x.2, z, h⟩, unique pos gram (graph _ _ _ _) h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup H]
variable {T : E → A →ₗᵢ[ℂ] A} {V : ℝ → A →ₗᵢ[ℂ] A} {k : E →ₗ[ℝ] ℝ} {v : E}
variable {e : H →+ E}

/-- The group-integrated form, its exact range, and its transformation
laws. The target carries the physical inner product. The kinematic domain
can have null vectors for that form. With infinite transverse volume a
test of positive length cannot have strong limits along every axis. -/
def PositiveSpace (p : Shifts T V k) (v : E) (e : H →+ E) (μ : Measure H)
    (c : ℝ) (R : Submodule ℂ J) : Prop :=
  let D := Clear (along T v) p.energy
  let η := left (along T v) p.energy
  0 < c ∧ ∃ (B : Submodule ℂ A) (i : B ≤ D) (F : B →ₗ[ℂ] J),
    Dense (B : Set A) ∧ F ≠ 0 ∧ LinearMap.range F = R ∧
    (∃ Q : (B ⧸ LinearMap.ker F) ≃ₗ[ℂ] R, ∀ d : B, (Q (Submodule.Quotient.mk d) : J) = F d) ∧
    (¬ IsFiniteMeasure μ → ∀ d : B, F d ≠ 0 →
      ∃ w, k w = 1 ∧ (d : A) ∉ Clear (along T w) p.energy) ∧
    (∀ d d' : B, Pairing μ (fun t => T (e t)) c
      (η (Submodule.inclusion i d), F d) (η (Submodule.inclusion i d'), F d')) ∧
    (∀ s (d : B), ∃ hd : V s (d : A) ∈ B, F ⟨_, hd⟩ = F d) ∧
    (∀ x (d : B), ∃ hd : T x (d : A) ∈ B,
      F ⟨_, hd⟩ = ((Real.exp (k x / 2) : ℝ) : ℂ) • F d) ∧
    (∀ y : J, (∃ d, ⟪y, F d⟫_ℂ ≠ 0) → Joint T V k B ((innerSL ℂ y).toLinearMap ∘ₗ F)) ∧
    ∀ ψ, Joint T V k B ψ → ∀ (S : Type) [Fintype S] (n : S → ℕ),
      Chance.Sure {f : ∀ j, Fin (n j + 2) → B |
        (∀ j, Bare.Tells V B.subtypeₗᵢ ψ (f j)) ∧
        ∀ j l, j ≠ l → Jointly.OneTime V B.subtypeₗᵢ (f j) (f l)}

theorem assemble [CompleteSpace A] (p : Shifts T V k) (hv : k v = 1) (plane : Plane e k)
    (pos : 0 < c)
    (gram : ∀ x ∈ G, ∀ y ∈ G, Pairing μ (fun t => T (e t)) c x y)
    (cov : ∀ t x z, (x, z) ∈ G → (T (e t) x, z) ∈ G)
    {R : Submodule ℂ J} (nonzero : ∃ z ∈ R, z ≠ 0)
    (into : ∀ x z, (x, z) ∈ G → z ∈ R)
    (onto : ∀ z ∈ R, ∃ d, (left (along T v) p.energy d, z) ∈ G) :
    PositiveSpace p v e μ c R := by
  let D := Clear (along T v) p.energy
  let η := left (along T v) p.energy
  let B := domain G η
  let F := reduce η pos gram
  have le : B ≤ D := fun _ h => h.choose
  have rng : LinearMap.range F = R := by
    apply le_antisymm
    · rintro _ ⟨d, rfl⟩
      exact into _ _ (graph η pos gram d)
    · intro z hz
      obtain ⟨d, hd⟩ := onto z hz
      obtain ⟨hy, ey⟩ := lift η pos gram d hd
      exact ⟨⟨_, hy⟩, ey⟩
  have h := p.axis hv
  obtain ⟨z, hz, nz⟩ := nonzero
  have moves : ∃ s y, V s y ≠ y := by
    obtain ⟨d, hd⟩ := onto z hz
    by_contra! no
    have zero := inner_self_eq_zero.mp (rejects p.energy (c := η d) (fun s => no s _) d)
    change (η d, z) ∈ G at hd
    rw [show η d = 0 from zero] at hd
    exact nz (unique pos gram hd G.zero_mem)
  have keep : ∀ d, η d = 0 → (d : A) ∈ B := fun d ed => ⟨d.2, 0, by
    change (η d, 0) ∈ G
    rw [ed]; exact G.zero_mem⟩
  obtain ⟨st, dif⟩ := large_of_kernel h keep
  have dense := nearly p.energy st dif
  have energy : ∀ s (d : B), ∃ hd : V s (d : A) ∈ B, F ⟨_, hd⟩ = F d := fun s d => by
    obtain ⟨hd, ed⟩ := left_move h s (includeTest G η d)
    exact lift η pos gram ⟨_, hd⟩ (z := F d) (by rw [show η ⟨_, hd⟩ = _ from ed]; exact graph η pos gram d)
  have shift : ∀ x (d : B), ∃ hd : T x (d : A) ∈ B,
      F ⟨_, hd⟩ = ((Real.exp (k x / 2) : ℝ) : ℂ) • F d := fun x d => by
    obtain ⟨a, ha⟩ := plane.full (x - k x • v) (by
      rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self])
    obtain ⟨hd, ed⟩ := split_shift p hv plane a (k x) (includeTest G η d)
    have eq : e a + k x • v = x := by rw [ha, sub_add_cancel]
    simp only [eq] at hd ed
    apply lift η pos gram ⟨_, hd⟩
    rw [show η ⟨_, hd⟩ = _ from ed]
    exact G.smul_mem _ (cov a _ _ (graph η pos gram d))
  refine ⟨pos, B, le, F, dense, ?_, rng, ?_, ?_, fun d d' => gram _ (graph η pos gram d)
    _ (graph η pos gram d'), energy, shift, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := (show z ∈ LinearMap.range F from rng.symm ▸ hz)
    intro eq
    exact nz (hd.symm.trans (by rw [eq, LinearMap.zero_apply]))
  · rw [← rng]
    exact ⟨F.quotKerEquivRange, fun d => rfl⟩
  · intro infinite d nd
    by_contra! all
    let a := η (includeTest G η d)
    have fixed := (all_axes p hv (includeTest G η d)).mp all
    have flat : ∀ t, T (e t) a = a := fun t => fixed _ (plane.flat t)
    have hd : (a, F d) ∈ G := graph η pos gram d
    have i : Integrable (fun t => ⟪a, T (e t) a⟫_ℂ) μ := (gram _ hd _ hd).1
    simp only [flat] at i
    have az : a = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      by_contra nz'
      exact infinite ((integrable_const_iff_isFiniteMeasure nz').mp i)
    rw [az] at hd
    exact nd (unique pos gram hd G.zero_mem)
  · intro y hy
    obtain ⟨d₀, h₀⟩ := hy
    refine ⟨fun _ hd => (le hd).1, dense, fun q => h₀ (LinearMap.congr_fun q d₀), ?_, ?_⟩
    · intro s d
      obtain ⟨hd, ed⟩ := energy s d
      exact ⟨hd, congrArg (inner ℂ y) ed⟩
    · intro x d
      obtain ⟨hd, ed⟩ := shift x d
      refine ⟨hd, ?_⟩
      show ⟪y, F ⟨_, hd⟩⟫_ℂ = _ * ⟪y, F d⟫_ℂ
      rw [ed, inner_smul_right]
  · intro ψ q S _ n
    obtain ⟨s, y, hy⟩ := p.energy.moved moves
    have ne : (⟨V s (y : A) - y, dif s y⟩ : B) ≠ 0 :=
      fun eq => hy (Subtype.ext (congrArg (fun t : B => (t : A)) eq))
    exact Zoom.tells p.energy q.energies q.dense st
      (Stretched.away h ne (a := s) (z := (y : A)) rfl) q.some q.energy n

end Transverse.Metric

namespace Transverse.Regular
open MeasureTheory Stretched Lengths Transverse.Metric
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {U V : ℝ → J →ₗᵢ[ℂ] J}

/-- One normalization constant for all vectors in this packet model. -/
noncomputable def weight : ℝ := ∫ t, kernel t

theorem weight_pos : 0 < weight :=
  integral_pos_of_integrable_nonneg_nonzero kernel_cont
    (kernel_cont.integrable_of_hasCompactSupport kernel_support) kernel_nonneg kernel_pos.ne'

def generators (R : Submodule ℂ J) : Set (room J × J) :=
  {p | ∃ a, ∃ z ∈ R, p = (put a z, z)}

def packetGraph (R : Submodule ℂ J) := Submodule.span ℂ (generators R)

theorem generator {R : Submodule ℂ J} (a : H) {z : J} (hz : z ∈ R) :
    (put a z, z) ∈ packetGraph R := Submodule.subset_span ⟨a, z, hz, rfl⟩

theorem packet_formula (m : Motion U) (R : Submodule ℂ J) :
    ∀ x ∈ packetGraph R, ∀ y ∈ packetGraph R,
      Pairing (A := room J) (J := J) (H := H) volume (fun t => shifts U (side t)) weight x y := by
  apply on_span
  rintro _ ⟨a, z, _, rfl⟩ _ ⟨b, w, _, rfl⟩
  refine ⟨translated_integrable m a z _ (in_sums b w), ?_⟩
  change (∫ t, ⟪packet a z, act t (U 0) (packet b w)⟫_ℂ) = (weight : ℂ) * ⟪z,w⟫_ℂ
  simp only [act_packet, m.none, packet_inner, add_sub_assoc]
  rw [integral_mul_const, integral_complex_ofReal, integral_add_right_eq_self]
  rfl

theorem graph_shift (m : Motion U) {R : Submodule ℂ J} (a : H) (x : room J) (z : J)
    (h : (x, z) ∈ packetGraph R) : (shifts U (side a) x, z) ∈ packetGraph R := by
  refine stable_on_span (Q := generators R) (shifts U (side a)) ?_ _ h
  rintro _ ⟨b, w, hw, rfl⟩
  refine ⟨a + b, w, hw, ?_⟩
  show (run a (U 0) (put b w), w) = _
  rw [run_put, m.none]

theorem graph_into {R : Submodule ℂ J} (x : room J) (z : J)
    (h : (x, z) ∈ packetGraph R) : z ∈ R := by
  have le : packetGraph R ≤ R.comap (LinearMap.snd ℂ (room J) J) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, _, hz, rfl⟩
    exact hz
  exact le h

/-- **Positive joint space.** On the stated dense domain the normalized
group integral is an inner product after dividing out zero lengths. Its
range before completion is exactly the original affine solution range. -/
theorem positive_space [CompleteSpace J] (h : Stretches U V 1) (moves : ∃ s z, V s z ≠ z) :
    PositiveSpace (laws h) axis side volume weight (LinearMap.range (left U h.second)) := by
  refine assemble (laws h) (show rate axis = 1 from rfl) plane weight_pos
    (packet_formula h.first (LinearMap.range (left U h.second)))
    (graph_shift h.first) ?_ graph_into ?_
  · obtain ⟨d, hd⟩ : ∃ d, left U h.second d ≠ 0 := by
      by_contra! all
      exact left_some h moves (LinearMap.ext all)
    exact ⟨_, ⟨d, rfl⟩, hd⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨hy, ey⟩ := put_limit h 0 d
    exact ⟨⟨_, hy⟩, by rw [ey]; exact generator _ ⟨d, rfl⟩⟩

#print axioms Transverse.Metric.on_span
#print axioms Transverse.Metric.unique
#print axioms Transverse.Metric.assemble
#print axioms packet_formula
#print axioms positive_space

end Transverse.Regular
