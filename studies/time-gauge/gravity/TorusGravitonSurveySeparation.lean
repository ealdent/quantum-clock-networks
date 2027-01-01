import TorusGravitonSurveyReport
import TorusGravitonSurveyWedge
import TorusGravitonSurveyInverse

/-! # The secondary observation resolves exactly the reference-launch ambiguity -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}

variable {K : Set Parameters} {r q : Scene}

def scenes (K : Set Parameters) : Set Scene := K ×ˢ {z : ℂ | ‖z‖ = 1}

theorem compact_scenes (hK : IsCompact K) : IsCompact (scenes K) := by
  apply hK.prod
  simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0:ℂ) 1

theorem scene_mem (n : ℕ) {p : Parameters} (hp : p ∈ K) : scene n p ∈ scenes K :=
  ⟨hp,turn_unit _⟩

def target (r : Scene) := code r.1

theorem target_reference (hr : r.1.2.1 = 0) (hk : r.1.1 ≠ 0) :
    target r = (r.1.2.2, 0, drift 0 (-4/r.1.1) r.1.2.2) := by
  simp [target,code,Edge.elapsed,Decode.W,drift,hr,rate_of_scale hk]

theorem correction_window (C : ℝ) :
    Tendsto (fun m : ℕ => C * (2 / Real.sqrt ((m:ℝ)+1))) atTop (𝓝 0) := by
  have hd : Tendsto (fun m : ℕ => Real.sqrt ((m:ℝ)+1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b^2))]
      with m hm
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b) ▸
      Real.sqrt_le_sqrt (hm.trans (le_add_of_nonneg_right zero_le_one)))
  simpa using (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop hd).const_mul C

theorem distinguish (hK : IsCompact K) (hk : ∀ p ∈ K, p.1 ≠ 0) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ scenes K, ∀ q ∈ scenes K,
      signature r = signature q →
      |correction m r - correction m q| ≤ 2 / Real.sqrt (m+1:ℝ) →
      dist (target r) (target q) < ε := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (f:=fun p => 1 - exp (-p.2.2)) (by fun_prop)
  simp only [Real.norm_eq_abs] at hC
  have he' : 0 < ε / 3 := by positivity
  filter_upwards [compact_drift hK hk he',
    (correction_window C).eventually (gt_mem_nhds he')] with m h₁ h₂ r hr q hq hs hc
  have hkr := hk r.1 hr.1
  have hkq := hk q.1 hq.1
  rcases inverse hkr hkq hr.2 hq.2 hs with h | h | ⟨hx,hy,ht⟩
  · rw [target,target,h,dist_self]
    exact he
  · rw [target,target,code_iff.mpr (.inr h),dist_self]
    exact he
  rw [target_reference hx hkr,target_reference hy hkq,Prod.dist_eq,
    Prod.dist_eq,ht,dist_self,dist_self]
  refine max_lt he (max_lt he ?_)
  rw [Real.dist_eq]
  have hr' := h₁ r.1 hr.1
  have hq' := h₁ q.1 hq.1
  have hη := (mul_le_mul (hC q.1 hq.1) hc (abs_nonneg _)
    ((abs_nonneg _).trans (hC q.1 hq.1))).trans_lt h₂
  rw [← abs_mul,reference hkr hx,reference hkq hy,ht,mul_sub] at hη
  rw [ht] at hr'
  rw [abs_lt] at hη hr' hq' ⊢
  constructor <;> linarith only [hη.1,hη.2,hr'.1,hr'.2,hq'.1,hq'.2]

abbrev Table (K : Set Parameters) := Fit (scenes K) signature correction target

theorem table_exists (hK : IsCompact K) (hne : K.Nonempty) (hk : ∀ p ∈ K, p.1 ≠ 0) :
    Nonempty (Table K) := by
  obtain ⟨p,hp⟩ := hne
  exact fit (compact_scenes hK) ⟨_,scene_mem 0 hp⟩
    (signature_continuous.mono (fun _ hr => hr.2))
    (correction_continuous (fun r hr => hk r.1 hr.1))
    ((code_continuous hk).comp continuous_fst.continuousOn fun _ hr => hr.1)
    (fun _ he => distinguish hK hk he)

#print axioms compact_scenes
#print axioms scene_mem
#print axioms target_reference
#print axioms correction_window
#print axioms distinguish
#print axioms table_exists

end ADM.Quantum.Osgood.Pair.Survey
