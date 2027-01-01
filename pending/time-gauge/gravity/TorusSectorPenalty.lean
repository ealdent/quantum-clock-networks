import TorusSectorSupport

/-! # Restrict a compact set of possible centers by one nonnegative observation -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable (F G : Test)

def Test.deduct (r : ℝ) : Test where
  f z := F.f z - r * G.f z
  cont := F.cont.sub (continuous_const.mul G.cont)
  bounded := by
    obtain ⟨M,hM⟩ := F.bounded
    obtain ⟨N,hN⟩ := G.bounded
    refine ⟨M+|r| * N,fun z => (abs_sub _ _).trans ?_⟩
    rw [abs_mul]
    exact add_le_add (hM z) (mul_le_mul_of_nonneg_left (hN z) (abs_nonneg _))
  inv j v z := by dsimp only; rw [F.inv j v z,G.inv j v z]

theorem Test.eval_deduct (r : ℝ) (ψ : ℝ → ↥neutral) (h : ℝ) :
    (F.deduct G r).eval ψ h = F.eval ψ h - r * G.eval ψ h := by
  simp only [eval,husimi,deduct,sub_mul,mul_assoc]
  rw [integral_sub (F.integrable _ _) ((G.integrable _ _).const_mul r),integral_const_mul]

theorem compact_penalty (hc : IsCompact K) (hn : ∀ z ∈ K, 0 ≤ G.f z)
    (h0 : ∀ z ∈ K, G.f z = 0 → F.f z ≤ B) {r : ℝ} (hr : B < r) :
    ∃ A : ℝ, ∀ z ∈ K, (F.deduct G A).f z ≤ r := by
  let D := K ∩ {z | r ≤ F.f z}
  have hD : IsCompact D := hc.inter_right (isClosed_le continuous_const F.cont)
  by_cases h : D.Nonempty
  · obtain ⟨w,hw,hw'⟩ := hD.exists_isMinOn h G.cont.continuousOn
    have hw0 : 0 < G.f w := (hn w hw.1).lt_of_ne (fun e =>
      hr.not_ge (hw.2.trans (h0 w hw.1 e.symm)))
    obtain ⟨M,hM⟩ := F.bounded
    let A := (|M-r| / G.f w)
    have ha : 0 ≤ A := by unfold A; positivity
    refine ⟨A,fun z hz => ?_⟩
    change F.f z - A * G.f z ≤ r
    rcases le_total (F.f z) r with hle|hle
    · exact (sub_le_self _ (mul_nonneg ha (hn z hz))).trans hle
    have h1 := mul_le_mul_of_nonneg_left (hw' (show z ∈ D from ⟨hz,hle⟩)) ha
    have h2 : A * G.f w = |M-r| := div_mul_cancel₀ _ hw0.ne'
    linarith only [h1,h2,le_abs_self (M-r),(le_abs_self _).trans (hM z)]
  refine ⟨0,fun z hz => ?_⟩
  have ht : F.f z < r := lt_of_not_ge (fun hle => h ⟨z,hz,hle⟩)
  simpa [Test.deduct] using ht.le

theorem Supported.cut (hp : Supported K ψ) (hc : IsCompact K) (hn : ∀ z ∈ K, 0 ≤ G.f z)
    (hz : Tendsto (G.eval ψ) (𝓝[>] 0) (𝓝 0)) :
    Supported (K ∩ {z | G.f z = 0}) ψ := by
  refine ⟨hp.unit,fun J m hu r hr => ?_⟩
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  obtain ⟨A,hA⟩ := compact_penalty J G hc hn (fun z hv hz => hu z ⟨hv,hz⟩) hs
  have ha := hz.const_mul A
  rw [mul_zero] at ha
  filter_upwards [hp.upper _ s hA t ht,ha.eventually (gt_mem_nhds
    (sub_pos.mpr ht'))] with h h1 h2
  rw [Test.eval_deduct] at h1
  linarith

#print axioms Test.eval_deduct
#print axioms compact_penalty
#print axioms Supported.cut

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
