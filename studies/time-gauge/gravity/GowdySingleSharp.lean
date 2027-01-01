import GowdySingleLaw

/-! # Exact criterion for a uniform one-state clock -/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]
open Set Physical
open Endpoints.Tomography (logs UniqueDiagonal)

def restore (x : Pair) : Point :=
  (⟨Real.exp x.1,Real.exp_pos _⟩,⟨Real.exp x.2,Real.exp_pos _⟩)

theorem restore_continuous : Continuous restore :=
  (continuous_fst.rexp.subtype_mk _).prodMk (continuous_snd.rexp.subtype_mk _)

theorem restore_logs (z : Point) : restore (logs z) = z :=
  Prod.ext (Subtype.ext (Real.exp_log z.1.property)) (Subtype.ext (Real.exp_log z.2.property))

/-- Finitely many answer cells at even one fixed error bar force bounded
log areas, equivalently relatively compact support in the positive quadrant. -/
theorem readable_compact {K : Set Point} (h : Readable K) : IsCompact (closure K) := by
  obtain ⟨R,hR⟩ := h 1 zero_lt_one 1 zero_lt_one
  let M := 1 + ∑ i, ‖R.table i‖
  let S := restore '' Metric.closedBall 0 M
  have hc : IsCompact S := (isCompact_closedBall _ _).image restore_continuous
  have hsub : K ⊆ S := by
    intro z hz
    obtain ⟨i,hi⟩ := R.finite_range hR z hz
    refine ⟨logs z,?_,restore_logs z⟩
    rw [Metric.mem_closedBall]
    have hT : dist (R.table i) 0 ≤ ∑ j, ‖R.table j‖ := by
      rw [dist_zero_right]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (R.table j)) (Finset.mem_univ i)
    exact (dist_triangle _ (R.table i) _).trans (add_le_add hi.le hT)
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal hsub hc.isClosed)

/-- One finite instrument and one classical answer per outcome. -/
structure Reader where
  Outcome : Type
  [finite : Fintype Outcome]
  device : Instrument Outcome fixed
  table : Outcome → Pair

attribute [instance] Reader.finite

def Reader.failure (T : Reader) (x : fixed) (z : Point) (δ : ℝ) :=
  risk x T.device T.table z δ

def Design.reader {K : Set Point} (d : Design K) (hK : IsCompact K) (r : ℝ) : Reader where
  Outcome := Tape d.Letter (Design.lengthFor r)
  device := d.measure r (Design.lengthFor r)
  table := d.table hK (Design.lengthFor r)

/-- The set of launch sites is fixed across radius, target resolution and
confidence. At a given radius the reader is one finite POVM, also fixed
in advance across all unknown endpoint pairs and requested precisions. -/
def SingleShot (K : Set Point) : Prop :=
  ∃ (S : Finset ℕ) (T : ℝ → Reader), ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ r : ℝ, 1 ≤ r → ∀ z ∈ K, (T r).failure (prepared S r) z δ ≤ C / Real.sqrt r

theorem single_of_compact {K : Set Point} (hK : IsCompact (closure K))
    (hu : UniqueDiagonal (closure K)) : SingleShot K := by
  obtain ⟨d⟩ := design hK
  refine ⟨d.sites,d.reader hK,fun δ hd => ?_⟩
  obtain ⟨C,hC,h⟩ := d.uniform_rate hK hu hd
  exact ⟨C,hC,fun r hr z hz => h r hr z (subset_closure hz)⟩

theorem SingleShot.readable {K : Set Point} (h : SingleShot K) : Readable K := by
  obtain ⟨S,T,h⟩ := h
  intro δ hd ε he
  obtain ⟨C,hC,h⟩ := h δ hd
  let r := 1 + (C/ε)^2
  have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hp : C / Real.sqrt r < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hr)),
      mul_comm,←div_lt_iff₀ he]
    exact (Real.lt_sqrt (by positivity)).mpr (lt_one_add _)
  refine ⟨Detector.ofInstrument _ (prepared_unit S hr) (T r).device (T r).table,?_⟩
  exact fun z hz => (h r hr z hz).trans_lt hp

/-- Sharp for arbitrary subsets of the positive area plane. The obstruction
holds for all finite continuous detectors and arbitrary physical inputs.
The converse uses the specific standing rings and a true physical POVM. -/
theorem single_iff (K : Set Point) :
    SingleShot K ↔ IsCompact (closure K) ∧ UniqueDiagonal (closure K) := by
  exact ⟨fun h => ⟨readable_compact h.readable,readable_diagonal h.readable⟩,
    fun h => single_of_compact h.1 h.2⟩

theorem readable_iff (K : Set Point) : Readable K ↔ SingleShot K := by
  exact ⟨fun h => (single_iff _).mpr ⟨readable_compact h,readable_diagonal h⟩,
    SingleShot.readable⟩

#print axioms single_iff
#print axioms readable_iff

end ADM.Gowdy.Single
