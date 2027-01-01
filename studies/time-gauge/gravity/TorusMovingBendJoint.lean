import TorusMovingBendFields

/-! # Analytic scalar fields of two independent chart inputs -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c}

open TorusAtlas.Smooth (fundamental fold_cell)

abbrev Duo := Input × Input
def diagonal (s : ℝ) : Duo := (center s,center s)

def Joint (s : ℝ) (F : Duo → R) : Prop :=
  ∀ x, AnalyticAt ℝ (fun t : Duo × Point => eval t.2 (F t.1)) (diagonal s,x)

namespace Joint

variable {F G : Duo → R} {A : Input → R}

theorem lift (h : JointAt (center s) A) (L : Duo →L[ℝ] Input)
    (he : L (diagonal s) = center s) : Joint s (fun p => A (L p)) := by
  intro x
  let a : Duo × Point →L[ℝ] Input × Point :=
    (L.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have hh := h x
  rw [← he] at hh
  exact hh.comp (f:=a) (g:=fun z : Input × Point => eval z.2 (A z.1))
    (x:=(diagonal s,x)) (a.analyticAt _)

theorem left (h : JointAt (center s) A) : Joint s (fun p => A p.1) :=
  lift h (ContinuousLinearMap.fst ℝ _ _) rfl

theorem right (h : JointAt (center s) A) : Joint s (fun p => A p.2) :=
  lift h (ContinuousLinearMap.snd ℝ _ _) rfl

theorem zero : Joint s (fun _ => 0) := left JointAt.zero

theorem add (hf : Joint s F) (hg : Joint s G) : Joint s (fun p => F p + G p) := by
  intro x
  simp only [map_add]
  exact (hf x).add (hg x)

theorem sub (hf : Joint s F) (hg : Joint s G) : Joint s (fun p => F p - G p) := by
  intro x
  simp only [map_sub]
  exact (hf x).sub (hg x)

theorem mul (hf : Joint s F) (hg : Joint s G) : Joint s (fun p => F p * G p) := by
  intro x
  simp only [map_mul]
  exact (hf x).mul (hg x)

theorem scale (hf : Joint s F) (r : ℝ) : Joint s (fun p => r • F p) := by
  intro x
  simp only [map_smul,smul_eq_mul]
  exact analyticAt_const.mul (hf x)

theorem neg (hf : Joint s F) : Joint s (fun p => -F p) := by
  intro x
  simp only [map_neg]
  exact (hf x).neg

theorem d (hf : Joint s F) (k : I) : Joint s (fun p => chart.d k (F p)) := by
  intro x
  let T := fun y : Duo × Point => fun z : Point => eval z (F y.1)
  have ht : ContDiffAt ℝ ω (Function.uncurry T) ((diagonal s,x),x) :=
    (hf x).contDiffAt.comp (f:=fun p : (Duo × Point) × Point => (p.1.1,p.2))
      ((diagonal s,x),x) (by fun_prop)
  have hd : ContDiffAt ℝ ω (fun y => fderiv ℝ (T y) y.2) (diagonal s,x) :=
    ht.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)
  exact (hd.clm_apply (contDiffAt_const (c:=axis k))).analyticAt

theorem lip (h : Joint s F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s), ∀ x : Point,
      |eval x (F p.1 - F p.2)| ≤ C * ‖p.1-p.2‖ := by
  let P (S : Set Point) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
    ∀ x ∈ S, |eval x (F p.1 - F p.2)| ≤ C * ‖p.1-p.2‖
  have h₀ : P ∅ := ⟨1,one_pos,Eventually.of_forall fun _ _ hx => False.elim hx⟩
  have hm : ∀ ⦃S T : Set Point⦄, S ⊆ T → P T → P S := by
    rintro S T hs ⟨C,hC,hT⟩
    exact ⟨C,hC,hT.mono fun _ hp x hx => hp x (hs hx)⟩
  have hu : ∀ ⦃S T : Set Point⦄, P S → P T → P (S ∪ T) := by
    rintro S T ⟨C,hC,hS⟩ ⟨D,hD,hT⟩
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [hS,hT] with p hp hq x hx
    rcases hx with hx|hx
    · exact (hp x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hq x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hn : ∀ x ∈ fundamental, ∃ T ∈ 𝓝[fundamental] x, P T := by
    intro x _
    obtain ⟨C,U,hU,hL⟩ := ((h x).contDiffAt (n:=1)).exists_lipschitzOnWith
    rw [nhds_prod_eq] at hU
    obtain ⟨V,hV,T,hT,hsub⟩ := mem_prod_iff.mp hU
    refine ⟨T,mem_nhdsWithin_of_mem_nhds hT,C+1,by positivity,?_⟩
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hV hV] with p hp y hy
    have h₁ : (p.1,y) ∈ U := hsub ⟨hp.1,hy⟩
    have h₂ : (p.2,y) ∈ U := hsub ⟨hp.2,hy⟩
    have he := hL.dist_le_mul _ h₁ _ h₂
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at he
    rw [map_sub]
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  obtain ⟨C,hC,hV⟩ := (show IsCompact fundamental from isCompact_Icc).induction_on
    (p:=P) h₀ hm hu hn
  refine ⟨C,hC,?_⟩
  filter_upwards [hV] with p hp x
  obtain ⟨y,hy,he⟩ := fold_cell x
  rw [← he]
  exact hp y hy

theorem small (h : Joint s F) (hz : F (diagonal s) = 0) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s), ∀ x : Point, |eval x (F p)| ≤ ε := by
  obtain ⟨C,_,hC⟩ := h.lip
  have ht : Tendsto (fun p => (p,diagonal s)) (𝓝 (diagonal s)) (𝓝 (diagonal s,diagonal s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hn : ∀ᶠ p in 𝓝 (diagonal s), C * ‖p - diagonal s‖ < ε := by
    exact (show Continuous (fun p => C * ‖p - diagonal s‖) by fun_prop).continuousAt.eventually
      (p:=fun y => y < ε) (gt_mem_nhds (by simpa using he))
  filter_upwards [ht.eventually hC,hn] with p hx hx' x
  simpa only [hz, sub_zero] using (hx x).trans hx'.le

#print axioms left
#print axioms right
#print axioms d
#print axioms lip
#print axioms small
end Joint
end ADM.Quantum.Motion.Moving
