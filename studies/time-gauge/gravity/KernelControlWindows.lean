import SplitPaths
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth disjoint tests in every pair of torus neighborhoods

Supports are periodic on the cover. A test is localized in U when
every point of its support has a representative in U on which all
periodic fields take the same values. No choice at a seam enters
the mean or its estimates.
-/

noncomputable section
namespace TorusSpace.KernelControl
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 550000

private def box : Set Point := Icc (fun _ => -Real.pi) (fun _ => Real.pi)

private theorem representative (x : Point) : ∃ y ∈ box, ∀ f : R, eval y f = eval x f := by
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) (-Real.pi)).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) (-Real.pi)).exists
  obtain ⟨c, hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) (-Real.pi)).exists
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at ha hb hc
  let y := x - a • ((2*Real.pi) • axis 0) - b • ((2*Real.pi) • axis 1) -
    c • ((2*Real.pi) • axis 2)
  refine ⟨y, ?_, fun f => ?_⟩
  · have bounds (i : Fin 3) : y i ∈ Icc (-Real.pi) Real.pi := by
      fin_cases i
      · simpa [y, axis, mul_comm] using Ico_subset_Icc_self ha
      · simpa [y, axis, mul_comm] using Ico_subset_Icc_self hb
      · simpa [y, axis, mul_comm] using Ico_subset_Icc_self hc
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  · unfold y
    exact ((periodic f 2).sub_zsmul_eq c).trans
      (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))

private def gap : R := ∑ i : Fin 3, (1 - cs i)

private theorem gap_zero : eval 0 gap = 0 := by
  simp only [gap,map_sum,map_sub,map_one,cs_eval,Pi.zero_apply,Real.cos_zero,sub_self,
    Finset.sum_const_zero]

private theorem gap_pos (y : Point) (hy : y ∈ box) (hn : y ≠ 0) : 0 < eval y gap := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have a : -(2 * Real.pi) < y i := by linarith [hy.1 i, Real.pi_pos]
  have b : y i < 2 * Real.pi := by linarith [hy.2 i, Real.pi_pos]
  have ne := mt (Real.cos_eq_one_iff_of_lt_of_lt a b).mp hi
  simp only [gap, map_sum, map_sub, map_one, cs_eval]
  exact Finset.sum_pos' (fun j _ => sub_nonneg.mpr (Real.cos_le_one _))
    ⟨i,Finset.mem_univ _,sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) ne)⟩

private theorem small_gap (x : Point) {U : Set Point} (hU : U ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ box, eval y gap < c → y + x ∈ U := by
  obtain ⟨W,hWU,hW,hx⟩ := mem_nhds_iff.mp hU
  let K := box ∩ (fun y => y + x) ⁻¹' Wᶜ
  have compact : IsCompact K :=
    (show IsCompact box from isCompact_Icc).inter_right
      (hW.isClosed_compl.preimage (continuous_id.add continuous_const))
  by_cases hn : K.Nonempty
  · obtain ⟨b,hb,hmin⟩ := compact.exists_isMinOn hn (smooth gap).continuous.continuousOn
    have ne : b ≠ 0 := by
      intro e
      exact hb.2 (show b + x ∈ W by rwa [e, zero_add])
    refine ⟨eval b gap, gap_pos b hb.1 ne, fun y hy he => hWU ?_⟩
    by_contra h
    exact he.not_ge (hmin (show y ∈ K from ⟨hy,h⟩))
  · refine ⟨1, one_pos, fun y hy _ => hWU ?_⟩
    by_contra h
    exact hn ⟨y,hy,h⟩

private def cutoff (c : ℝ) : R :=
  ⟨fun y => Real.smoothTransition (c - eval y gap),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (smooth gap)), by
      intro i y
      exact congrArg (fun r => Real.smoothTransition (c - r)) (periodic gap i y)⟩

/-- A positive test with unit mean carried by the image of U on the torus. -/
structure Window (U : Set Point) (f : R) : Prop where
  nonneg : ∀ y, 0 ≤ eval y f
  unit : avg f = 1
  localize : ∀ y, eval y f ≠ 0 → ∃ y' ∈ U, ∀ a : R, eval y' a = eval y a

theorem window (x : Point) {U : Set Point} (hU : U ∈ 𝓝 x) :
    ∃ f : R, Window U f := by
  obtain ⟨c,hc,hs⟩ := small_gap x hU
  let a := translate (-x) (cutoff c)
  have e (y : Point) : eval y a = Real.smoothTransition (c - eval (y - x) gap) := by
    rw [sub_eq_add_neg]
    rfl
  have hn (y : Point) : 0 ≤ eval y a := by rw [e]; exact Real.smoothTransition.nonneg _
  have hp : 0 < avg a := avg_pos_of_point _ hn x (by
    rw [e,sub_self,gap_zero,sub_zero]
    exact Real.smoothTransition.pos_of_pos hc)
  refine ⟨(avg a)⁻¹ • a, ⟨fun y => ?_, ?_, fun y hy => ?_⟩⟩
  · rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (hn y)
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  · obtain ⟨w,hw,he⟩ := representative (y-x)
    have hg : eval w gap < c := by
      rw [he]
      by_contra! h
      apply hy
      rw [map_smul, e, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), smul_zero]
    refine ⟨w+x, hs w hw hg, fun b => ?_⟩
    simpa only [eval_translate, sub_add_cancel] using he (translate x b)

private theorem distinct_in (x y : Point) {V : Set Point} (hV : IsOpen V) (hy : y ∈ V) :
    ∃ b ∈ V, Distinct x b := by
  by_cases h : Distinct x y
  · exact ⟨y,hy,h⟩
  have he : ∀ᶠ d : Point in 𝓝 0, y + d ∈ V := by
    have c : Continuous (fun d : Point => y + d) := continuous_const.add continuous_id
    exact c.continuousAt.eventually (hV.mem_nhds (by simpa using hy : y + 0 ∈ V))
  obtain ⟨d,hd,hd'⟩ := (distinct_near.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨f,hf⟩ := hd y
  exact ⟨y+d, hd', f, fun e => h ⟨f, fun t => hf (t.symm.trans e)⟩⟩

/-- Even when x and y coincide, two disjoint unit tests fit into any
joint neighborhood. Disjointness holds everywhere on the periodic cover. -/
theorem disjoint_windows (x y : Point) {P : Point × Point → Prop}
    (hp : ∀ᶠ p in 𝓝 (x,y), P p) :
    ∃ f g : R, (∀ a, 0 ≤ eval a f) ∧ avg f = 1 ∧
      (∀ b, 0 ≤ eval b g) ∧ avg g = 1 ∧ f * g = 0 ∧
      ∀ a b, eval a f ≠ 0 → eval b g ≠ 0 →
        ∃ a' b', P (a',b') ∧ (∀ r : R, eval a' r = eval a r) ∧
          (∀ r : R, eval b' r = eval b r) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨W,hWV,hW,hy⟩ := mem_nhds_iff.mp hV
  obtain ⟨b,hb,r,hr⟩ := distinct_in x y hW hy
  obtain ⟨s,t,hs,ht,hxs,hbt,hst⟩ := t2_separation hr
  let e := fun u => eval u r
  have ce : Continuous e := (smooth r).continuous
  obtain ⟨f,hf⟩ := window x (inter_mem hU ((hs.preimage ce).mem_nhds hxs))
  obtain ⟨g,hg⟩ := window b (inter_mem (hW.mem_nhds hb) ((ht.preimage ce).mem_nhds hbt))
  refine ⟨f,g,hf.nonneg,hf.unit,hg.nonneg,hg.unit,?_,?_⟩
  · apply eval_ext
    intro u
    rw [map_mul,map_zero]
    by_cases hu : eval u f = 0
    · rw [hu,zero_mul]
    by_cases hv : eval u g = 0
    · rw [hv,mul_zero]
    obtain ⟨a',ha',he⟩ := hf.localize u hu
    obtain ⟨b',hb',he'⟩ := hg.localize u hv
    exact (Set.disjoint_left.mp hst (show eval a' r ∈ s from ha'.2)
      (show eval a' r ∈ t by rw [he,← he' r]; exact hb'.2)).elim
  · intro a c ha hc
    obtain ⟨a',ha',he⟩ := hf.localize a ha
    obtain ⟨c',hc',he'⟩ := hg.localize c hc
    exact ⟨a',c', hUV (show (a',c') ∈ U ×ˢ V from ⟨ha'.1,hWV hc'.1⟩), he, he'⟩

private theorem mean_nonneg (u : R) (hu : ∀ x, 0 ≤ eval x u) : 0 ≤ avg u := by
  by_cases e : u = 0
  · rw [e,map_zero]
  obtain ⟨x,hx⟩ : ∃ x, eval x u ≠ 0 := by
    by_contra! h
    exact e (eval_ext fun y => by rw [h,map_zero])
  exact (avg_pos_of_point _ hu x (lt_of_le_of_ne (hu x) hx.symm)).le

/-- A normalized weighted mean inherits any bound valid on its support. -/
theorem mean_bound {f : R} (hn : ∀ x, 0 ≤ eval x f) (hu : avg f = 1)
    (a : R) (c ε : ℝ) (h : ∀ x, eval x f ≠ 0 → |eval x a - c| ≤ ε) :
    |avg (a * f) - c| ≤ ε := by
  have l := mean_nonneg (a*f - (c-ε) • f) (by
    intro x
    rw [map_sub,map_mul,map_smul,smul_eq_mul]
    by_cases hx : eval x f = 0
    · simp [hx]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (by linarith [(abs_le.mp (h x hx)).1]) (hn x)))
  have r := mean_nonneg ((c+ε) • f - a*f) (by
    intro x
    rw [map_sub,map_mul,map_smul,smul_eq_mul]
    by_cases hx : eval x f = 0
    · simp [hx]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (by linarith [(abs_le.mp (h x hx)).2]) (hn x)))
  rw [map_sub,map_smul,smul_eq_mul,hu,mul_one] at l r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Joint convergence at every spatial point is uniform on the cover,
by compactness of the common period cell. -/
theorem uniform_of_joint {F : ℕ → R} {f : R}
    (h : ∀ x : Point, Tendsto (fun p : ℕ × Point => eval p.2 (F p.1))
      (atTop ×ˢ 𝓝 x) (𝓝 (eval x f))) :
    TendstoUniformly (fun n x => eval x (F n)) (fun x => eval x f) atTop := by
  have hl : TendstoLocallyUniformly (fun n x => eval x (F n)) (fun x => eval x f) atTop := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr (fun x => ?_)
    exact ((((smooth f).continuous.continuousAt (x := x)).tendsto.comp tendsto_snd).prodMk_nhds
      (h x)).mono_right (nhds_le_uniformity _)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (show IsCompact box from isCompact_Icc)).mp hl.tendstoLocallyUniformlyOn
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  intro x
  obtain ⟨y,hy,he⟩ := representative x
  rw [← he f, ← he (F n)]
  exact hn y hy

theorem avg_of_joint {F : ℕ → R} {f : R}
    (h : ∀ x : Point, Tendsto (fun p : ℕ × Point => eval p.2 (F p.1))
      (atTop ×ˢ 𝓝 x) (𝓝 (eval x f))) :
    Tendsto (fun n => avg (F n)) atTop (𝓝 (avg f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_of_joint h) (ε/2) (half_pos hε)]
    with n hn
  have b := mean_bound (f := 1) (fun x => by rw [map_one]; exact zero_le_one)
    avg_one (F n - f) 0 (ε/2) (by
      intro x _
      rw [map_sub, sub_zero, abs_sub_comm]
      exact (Real.dist_eq _ _ ▸ hn x : |eval x f - eval x (F n)| < ε/2).le)
  rw [mul_one, map_sub, sub_zero] at b
  rw [Real.dist_eq]
  exact b.trans_lt (half_lt_self hε)

#print axioms window
#print axioms disjoint_windows
#print axioms mean_bound
#print axioms uniform_of_joint
#print axioms avg_of_joint
end TorusSpace.KernelControl
