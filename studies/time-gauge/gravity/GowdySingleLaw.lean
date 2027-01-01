import GowdySingleRisk

/-! # Necessary conditions for arbitrary endpoint-independent finite readouts

The lower bound uses only continuity, probability normalization, and
the exact identity for the zero-length propagator. It therefore applies
also to arbitrary finite continuous outcome laws on the final vector.
-/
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
open Weyl (Time)
open Endpoints.Tomography (logs logs_continuous logs_injective UniqueDiagonal)
open scoped Classical

/-- The lower bound even permits any continuous detector response to
the output state. The constructive scheme below actually uses a POVM. -/
structure Detector where
  Outcome : Type
  [finite : Fintype Outcome]
  input : fixed
  unit : ‖input‖ = 1
  prob : Outcome → fixed → ℝ
  cont : ∀ i, Continuous (prob i)
  nn : ∀ i x, 0 ≤ prob i x
  total : ∀ x, ‖x‖ = 1 → ∑ i, prob i x = 1
  table : Outcome → Pair

attribute [instance] Detector.finite

namespace Detector

def ofInstrument (x : fixed) (hx : ‖x‖ = 1) (B : Instrument A fixed) (f : A → Pair) :
    Detector where
  Outcome := A
  input := x
  unit := hx
  prob i u := B.born u i
  cont i := (B.branch i).continuous.norm.pow 2
  nn _ _ := sq_nonneg _
  total _ hu := B.born_unit hu
  table := f

variable (R : Detector)

def law (i : R.Outcome) (z : Point) := R.prob i (Physical.evolve z.1 z.2 R.input)

theorem law_cont (i : R.Outcome) : Continuous (R.law i) := by
  have hc : Continuous (fun z : Point => (z.1,z.2,R.input)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hu := Physical.evolve_joint.comp hc
  have hf := (R.cont i).comp hu
  simpa only [Function.comp_def,law] using hf

theorem law_total (z : Point) : ∑ i, R.law i z = 1 :=
  R.total _ ((Physical.evolve z.1 z.2).norm_map R.input |>.trans R.unit)

def failure (z : Point) (δ : ℝ) := ∑ i ∈ missed R.table z δ, R.law i z

theorem agrees (x : fixed) (hx : ‖x‖ = 1) (B : Instrument A fixed) (f : A → Pair)
    (z : Point) (δ : ℝ) : (ofInstrument x hx B f).failure z δ = risk x B f z δ := rfl

theorem closure_bound {K : Set Point} {δ ε : ℝ} (hd : 0 < δ)
    (h : ∀ z ∈ K, R.failure z δ < ε) {w : Point} (hw : w ∈ closure K) :
    R.failure w (2*δ) ≤ ε := by
  let U := {z | dist (logs w) (logs z) < δ}
  have hU : IsOpen U := isOpen_lt (continuous_const.dist logs_continuous) continuous_const
  have he : w ∈ closure (K ∩ U) := hU.closure_inter ⟨hw,by
    change dist (logs w) (logs w) < δ
    rwa [dist_self]⟩
  let F := missed R.table w (2*δ)
  let g := fun z => ∑ i ∈ F, R.law i z
  have hc : Continuous g := continuous_finset_sum _ fun i _ => R.law_cont i
  have hh : K ∩ U ⊆ {z | g z ≤ ε} := by
    rintro z ⟨hz,hu⟩
    have hs : F ⊆ missed R.table z δ := by
      intro i hi
      have ht := (Finset.mem_filter.mp hi).2
      change dist (logs w) (logs z) < δ at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        linarith only [ht,hu,dist_triangle (logs w) (logs z) (R.table i)]⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => R.nn i _)).trans (h z hz).le
  exact closure_minimal hh (isClosed_le hc continuous_const) he

/-- Two distinct equal-area points give identical physical vectors. -/
theorem diagonal_bound (s t : Time) {δ : ℝ}
    (hd : 2*δ ≤ dist (logs (s,s)) (logs (t,t))) :
    1 ≤ R.failure (s,s) δ + R.failure (t,t) δ := by
  rw [←R.law_total (s,s),failure,failure,missed,missed,
    Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : R.law i (t,t) = R.law i (s,s) := by simp only [law,evolve_self]
  have hp : 0 ≤ R.law i (s,s) := R.nn i _
  rw [e]
  have ht := dist_triangle_right (logs (s,s)) (logs (t,t)) (R.table i)
  split_ifs <;> linarith

theorem finite_range {K : Set Point} {δ : ℝ}
    (h : ∀ z ∈ K, R.failure z δ < 1) :
    ∀ z ∈ K, ∃ i, dist (logs z) (R.table i) < δ := by
  intro z hz
  by_contra! he
  have hF : missed R.table z δ = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => he i)
  exact (h z hz).ne (by rw [failure,hF,law_total])

end Detector

/-- Existence with an arbitrary finite continuous detector. -/
def Readable (K : Set Point) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ R : Detector, ∀ z ∈ K, R.failure z δ < ε

theorem readable_diagonal {K : Set Point} (h : Readable K) : UniqueDiagonal (closure K) := by
  intro s t hs ht
  by_contra hst
  let L := dist (logs (s,s)) (logs (t,t))
  have hp : 0 < L := dist_pos.mpr (fun e => hst (congrArg Prod.fst (logs_injective e)))
  obtain ⟨R,hR⟩ := h (L/4) (by positivity) (1/4) (by norm_num)
  have h₁ := R.closure_bound (by positivity) hR hs
  have h₂ := R.closure_bound (by positivity) hR ht
  have he := R.diagonal_bound s t (δ:=2*(L/4)) (by change 2*(2*(L/4)) ≤ L; linarith)
  linarith only [he,h₁,h₂]

#print axioms Detector.closure_bound
#print axioms Detector.diagonal_bound
#print axioms readable_diagonal

end ADM.Gowdy.Single
