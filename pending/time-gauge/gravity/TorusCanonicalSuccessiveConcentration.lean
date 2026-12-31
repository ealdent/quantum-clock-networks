import TorusCanonicalSuccessiveEvents
/-! # Concentration of the two printed readings for any true offsets -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open scoped Classical
open Spectrum (idealProb)

def Stable (B : Set (ℝ × ℝ)) (r t : Reading a) (e : ℝ) :=
  ∀ z : ℝ × ℝ, |r.val-z.1| < e → |t.val-z.2| < e → (z ∈ B ↔ (r.val,t.val) ∈ B)

theorem stable {B : Set (ℝ × ℝ)} {r t : Reading a} (hf : (r.val,t.val) ∉ frontier B) :
    ∃ e > (0:ℝ), Stable B r t e := by
  have hv : ∀ᶠ z in 𝓝 (r.val,t.val), z ∈ B ↔ (r.val,t.val) ∈ B := by
    by_cases h : (r.val,t.val) ∈ B
    · have hi : (r.val,t.val) ∈ interior B := by
        by_contra hn
        exact hf ⟨subset_closure h,hn⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz
      exact iff_of_true hz h
    have hi : (r.val,t.val) ∈ interior Bᶜ := by
      rw [interior_compl]
      exact fun hc => hf ⟨hc,fun h₀ => h (interior_subset h₀)⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz
    exact iff_of_false hz h
  obtain ⟨e,he,h⟩ := _root_.Metric.mem_nhds_iff.mp hv
  refine ⟨e,he,fun z hz ht => h ?_⟩
  rw [_root_.Metric.mem_ball,dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt hz ht

theorem display_error (R : Protocol P L Y) (h : ℝ) (hn : 0 < R.steps h)
    {B : Set (ℝ × ℝ)} {r t : Reading a} {e : ℝ} (he : 0 < e) (hs : Stable B r t e) :
    |displays R h B r t - (if (r.val,t.val) ∈ B then (1:ℝ) else 0)| ≤
      2 / ((R.steps h:ℝ) * L.margin e ^ 2) := by
  let G (r : Reading a) (i : R.Tape h) := if L.bad e r i then R.law h r i else 0
  have hg (r : Reading a) :
      ∑ i, G r i ≤ 1 / ((R.steps h:ℝ) * L.margin e ^ 2) := by
    have ho := L.ideal_risk he r hn
    rw [Trials.risk,Trials.mass,Finset.sum_filter] at ho
    exact ho
  have hq : ∑ i, ∑ j, (G r i * R.law h t j + R.law h r i * G t j) ≤
      2 / ((R.steps h:ℝ) * L.margin e ^ 2) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,R.law_total,mul_one]
    rw [← Finset.sum_mul,R.law_total,one_mul]
    exact (add_le_add (hg r) (hg t)).trans_eq (by rw [← add_div]; norm_num)
  let f (i j : R.Tape h) := R.law h r i * R.law h t j
  have hf : (∑ i, ∑ j, if (r.val,t.val) ∈ B then f i j else 0) =
      (if (r.val,t.val) ∈ B then 1 else 0) := by
    by_cases hm : (r.val,t.val) ∈ B <;>
      simp [hm,f,← Finset.mul_sum,R.law_total]
  rw [← hf,displays,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans hq)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have hp : 0 ≤ f i j := mul_nonneg (R.law_nonneg h r i) (R.law_nonneg h t j)
  have hs' : ¬L.bad e r i → ¬L.bad e t j →
      ((L.display i,L.display j) ∈ B ↔ (r.val,t.val) ∈ B) :=
    fun hi hj => hs _ (lt_of_not_ge hi) (lt_of_not_ge hj)
  change |(if (L.display i,L.display j) ∈ B then f i j else 0) -
    (if (r.val,t.val) ∈ B then f i j else 0)| ≤ _
  by_cases hi : L.bad e r i <;> by_cases hj : L.bad e t j
  · simp only [G,if_pos hi,if_pos hj]
    change _ ≤ f i j + f i j
    split_ifs <;> simp [abs_of_nonneg hp,hp]
  · simp only [G,if_pos hi,if_neg hj,mul_zero,add_zero]
    change _ ≤ f i j
    split_ifs <;> simp [abs_of_nonneg hp,hp]
  · simp only [G,if_neg hi,if_pos hj,zero_mul,zero_add]
    change _ ≤ f i j
    split_ifs <;> simp [abs_of_nonneg hp,hp]
  · simp [G,hi,hj,hs' hi hj]

theorem displays_limit (R : Protocol P L Y) {B : Set (ℝ × ℝ)} {r t : Reading a}
    (hf : (r.val,t.val) ∉ frontier B) :
    Tendsto (fun h => displays R h B r t) (𝓝[>] 0)
      (𝓝 (if (r.val,t.val) ∈ B then 1 else 0)) := by
  obtain ⟨e,he,hs⟩ := stable hf
  have hg : Tendsto (fun h => (R.steps h:ℝ) * L.margin e ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_natCast_atTop_atTop.comp R.grows).atTop_mul_const (by
      have := L.margin_pos he; positivity)
  have ht : Tendsto (fun h => 2 / ((R.steps h:ℝ) * L.margin e ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  refine _root_.Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [R.grows.eventually (eventually_gt_atTop 0),ht.eventually (gt_mem_nhds hε)]
    with h hn hh
  rw [Real.dist_eq]
  exact (display_error R h hn he hs).trans_lt hh

#print axioms stable
#print axioms display_error
#print axioms displays_limit

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
