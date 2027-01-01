import RadiationFlat
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
Uniform separation extends to every L¹ spectral density. The cutoff in physical
time may depend on that density. No compact support or moment assumptions.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal ComplexConjugate

namespace Radiation.Spectrum

open Flat

def amplitude (g : ℝ → ℂ) (t s : ℝ) := ∫ k : ℝ, wave t s k * g k

/-- The quantifier for s is *inside* the tail estimate. -/
def Fades (g : ℝ → ℂ) : Prop :=
  ∀ ε > (0:ℝ), ∃ L : ℝ, ∀ t : ℝ, L < |t| → ∀ s : ℝ, ‖amplitude g t s‖ < ε

variable {g h : ℝ → ℂ}

lemma integrable_wave (hg : Integrable g) (t s : ℝ) :
    Integrable (fun k => wave t s k * g k) :=
  hg.bdd_mul (wave_continuous t s).aestronglyMeasurable ⟨1, fun k => (norm_wave t s k).le⟩

lemma amplitude_sub (hg : Integrable g) (hh : Integrable h) (t s : ℝ) :
    amplitude (g - h) t s = amplitude g t s - amplitude h t s := by
  unfold amplitude
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_wave hg t s) (integrable_wave hh t s)

lemma amplitude_bound (g : ℝ → ℂ) (t s : ℝ) :
    ‖amplitude g t s‖ ≤ ∫ k : ℝ, ‖g k‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, norm_wave, one_mul]

lemma fades_zero : Fades (fun _ => 0) := by
  intro ε hε
  exact ⟨0, fun _ _ _ => by simpa [amplitude]⟩

lemma Fades.add (fg : Fades g) (fh : Fades h) (hg : Integrable g) (hh : Integrable h) :
    Fades (g + h) := by
  intro ε hε
  obtain ⟨L, hL⟩ := fg (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := fh (ε / 2) (half_pos hε)
  refine ⟨max L M, fun t ht s => ?_⟩
  have he : amplitude (g + h) t s = amplitude g t s + amplitude h t s := by
    unfold amplitude
    simp only [Pi.add_apply, mul_add]
    exact integral_add (integrable_wave hg t s) (integrable_wave hh t s)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  exact (add_lt_add (hL t (max_lt_iff.mp ht).1 s)
    (hM t (max_lt_iff.mp ht).2 s)).trans_eq (add_halves ε)

lemma Fades.sub (fg : Fades g) (fh : Fades h) (hg : Integrable g) (hh : Integrable h) :
    Fades (g - h) := by
  intro ε hε
  obtain ⟨L, hL⟩ := fg (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := fh (ε / 2) (half_pos hε)
  refine ⟨max L M, fun t ht s => ?_⟩
  rw [amplitude_sub hg hh]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hL t (max_lt_iff.mp ht).1 s)
    (hM t (max_lt_iff.mp ht).2 s)).trans_eq (add_halves ε))

lemma Fades.congr (fg : Fades g) (he : g =ᵐ[volume] h) : Fades h := by
  have heq : amplitude g = amplitude h := by
    funext t s
    apply integral_congr_ae
    filter_upwards [he] with k hk
    rw [hk]
  unfold Fades at *
  rwa [← heq]

/-- The approximation error is uniform simultaneously in both times. -/
lemma fades_of_approx (hg : Integrable g)
    (ha : ∀ ε > (0:ℝ), ∃ h : ℝ → ℂ, Integrable h ∧ Fades h ∧ (∫ k : ℝ, ‖g k - h k‖) < ε) :
    Fades g := by
  intro ε hε
  obtain ⟨h, hh, fh, he⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨L, hL⟩ := fh (ε / 2) (half_pos hε)
  refine ⟨L, fun t ht s => ?_⟩
  have hdiff := amplitude_bound (g - h) t s
  rw [amplitude_sub hg hh] at hdiff
  exact (norm_le_insert' _ (amplitude h t s)).trans_lt
    ((add_lt_add (hL t ht s) (hdiff.trans_lt he)).trans_eq (add_halves ε))

theorem fades_closed : IsClosed { f : ℝ →₁[volume] ℂ | Fades f } := by
  apply isClosed_of_closure_subset
  intro f hf
  apply fades_of_approx (L1.integrable_coeFn f)
  intro ε hε
  obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp hf ε hε
  refine ⟨u, L1.integrable_coeFn u, hu, ?_⟩
  rw [dist_eq_norm, L1.norm_eq_integral_norm] at hd
  refine lt_of_eq_of_lt ?_ hd
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f u] with k hk
  simp only [hk, Pi.sub_apply]

lemma fades_interval (c : ℂ) (a b : ℝ) : Fades ((Ioc a b).indicator fun _ => c) := by
  rcases le_or_gt a b with hab | hab
  · intro ε hε
    have hb := rate_pos b
    let M := 8 * ‖c‖ / ε
    have hM : 0 ≤ M := by unfold M; positivity
    refine ⟨M^2 / rate b, fun t ht s => ?_⟩
    rw [div_lt_iff₀ hb] at ht
    have ht' : t ≠ 0 := abs_pos.mp (lt_of_le_of_lt (by positivity : 0 ≤ M ^ 2 / rate b)
      ((div_lt_iff₀ hb).mpr ht))
    have hs := (Real.lt_sqrt hM).mpr ht
    have he : amplitude ((Ioc a b).indicator fun _ => c) t s =
        (∫ k in a..b, wave t s k) * c := by
      unfold amplitude
      simp_rw [← indicator_mul_right]
      rw [integral_indicator measurableSet_Ioc, integral_mul_const,
        intervalIntegral.integral_of_le hab]
    rw [he, norm_mul]
    refine (mul_le_mul_of_nonneg_right (integral_bound hab ht' s) (norm_nonneg c)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < Real.sqrt (|t| * rate b))]
    unfold M at hs
    rw [div_lt_iff₀ hε] at hs
    linarith
  rw [Ioc_eq_empty_of_le hab.le, indicator_empty]
  exact fades_zero

/-- Approximate by restrictions to any increasing exhaustion. -/
lemma fades_iUnion_mono (hg : Integrable g) (A : ℕ → Set ℝ)
    (hm : Monotone A) (hA : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, Fades ((A i).indicator g)) : Fades ((⋃ i, A i).indicator g) := by
  let B := ⋃ i, A i
  have hB : MeasurableSet B := MeasurableSet.iUnion hA
  apply fades_of_approx (hg.indicator hB)
  intro ε hε
  let e := fun (i : ℕ) x => ‖B.indicator g x - (A i).indicator g x‖
  have hi : Tendsto (fun i => ∫ x, e i x) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ + ‖g x‖)
    · exact fun i => ((hg.indicator hB).sub (hg.indicator (hA i))).norm.aestronglyMeasurable
    · exact hg.norm.add hg.norm
    · intro i
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ e i x from norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (norm_indicator_le_norm_self _ _)
        (norm_indicator_le_norm_self _ _))
    · refine ae_of_all _ fun x => tendsto_nhds_of_eventually_eq ?_
      by_cases hx : x ∈ B
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        filter_upwards [eventually_ge_atTop i] with j hj
        simp [e, hx, hm hj hi]
      · exact Eventually.of_forall fun i => by
          have hn : x ∉ A i := fun h => hx (mem_iUnion.mpr ⟨i,h⟩)
          simp [e, hx, hn]
  rw [integral_zero] at hi
  obtain ⟨i, hi⟩ := (hi.eventually (gt_mem_nhds hε)).exists
  exact ⟨(A i).indicator g, hg.indicator (hA i), hf i, hi⟩

lemma fades_iUnion_disjoint (hg : Integrable g) (A : ℕ → Set ℝ)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hA : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, Fades ((A i).indicator g)) : Fades ((⋃ i, A i).indicator g) := by
  let B := fun n : ℕ => ⋃ i < n, A i
  have hm : Monotone B := by
    intro n m h x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨lt_of_lt_of_le hi h, hx⟩⟩
  have hB (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA i
  have he : (⋃ n, B n) = ⋃ i, A i := by
    ext k
    simp only [B, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i+1,i,by omega,hi⟩
  rw [← he]
  apply fades_iUnion_mono hg B hm hB
  intro n
  induction n with
  | zero =>
    have hz : B 0 = ∅ := by simp [B]
    rw [hz, indicator_empty]
    exact fades_zero
  | succ n ih =>
    have heq : B (n+1) = B n ∪ A n := by
      ext x
      simp only [B, mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
        · exact Or.inr hx
        exact Or.inl ⟨i, h, hx⟩
      · rintro (⟨i, hi, hx⟩|hx)
        · exact ⟨i, by omega, hx⟩
        exact ⟨n, by omega, hx⟩
    have hd' : Disjoint (B n) (A n) := by
      unfold B
      exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun h => hd (ne_of_lt h)
    rw [heq, indicator_union_of_disjoint hd']
    exact ih.add (hf n) (hg.indicator (hB n)) (hg.indicator (hA n))

lemma fades_window (c : ℂ) (a b : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    Fades (S.indicator ((Ioc a b).indicator fun _ => c)) := by
  let g := (Ioc a b).indicator fun _ => c
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne)
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Fades (s.indicator g))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ))
    (isPiSystem_Ioc id id) ?_ ?_ ?_ ?_ S hS
  · dsimp only
    rw [indicator_empty]
    exact fades_zero
  · rintro _ ⟨l,u,_,rfl⟩
    unfold g
    rw [indicator_indicator, Ioc_inter_Ioc]
    exact fades_interval c _ _
  · intro s hs hf
    rw [indicator_compl]
    exact (fades_interval c a b).sub hf hg (hg.indicator hs)
  · intro s hd hs hf
    exact fades_iUnion_disjoint hg s hd hs hf

/-- Spectral decay on the line, uniform over the entire auxiliary orbit. -/
theorem uniform_L1 (hg : Integrable g) : Fades g := by
  refine Integrable.induction Fades ?_ ?_ fades_closed ?_ hg
  · intro c S hS hfin
    let A := fun n : ℕ => Ioc (-(n:ℝ)) (n:ℝ)
    have hA : (⋃ n, A n) = univ := by
      apply iUnion_eq_univ_iff.mpr
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by unfold A; constructor <;> linarith [le_abs_self x, neg_le_abs x]⟩
    have hm : Monotone A := by
      intro n m h
      exact Ioc_subset_Ioc (neg_le_neg (by exact_mod_cast h)) (by exact_mod_cast h)
    have hI : Integrable (S.indicator fun _ => c) :=
      (integrable_indicator_iff hS).mpr (integrableOn_const hfin.ne)
    have hf : ∀ i, Fades ((A i).indicator (S.indicator fun _ => c)) := by
      intro i
      rw [indicator_indicator, inter_comm, ← indicator_indicator]
      exact fades_window c _ _ S hS
    simpa only [hA, indicator_univ] using
      fades_iUnion_mono hI A hm (fun _ => measurableSet_Ioc) hf
  · exact fun _ _ _ hg hh fg fh => fg.add fh hg hh
  · exact fun _ _ h _ fg => fg.congr h

end Radiation.Spectrum

#print axioms Radiation.Spectrum.fades_closed
#print axioms Radiation.Spectrum.fades_interval
#print axioms Radiation.Spectrum.fades_window
#print axioms Radiation.Spectrum.uniform_L1
