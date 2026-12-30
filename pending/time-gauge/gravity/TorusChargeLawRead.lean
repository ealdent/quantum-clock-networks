import TorusSector

/-! # Joint signed momentum on the chart and on occupation space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
open Filter Set TorusSpace Sector
open LatticeCharge (Site)
open TorusAtlas.Clip.Defect
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open SymbolTest (test test_bound test_continuous test_invariant cutoff cutoff_sum
  cutoff_nonneg block block_bound)
open TorusQuantum (Mode)
variable {K : Set Labels} {t : ℝ}

/-- The sign agrees with the chart constraint and the omitted occupation charge. -/
def charge (t : ℝ) (z : Labels) (j : I) := -test t j z

def tail (p : Finset Site × ℝ) (μ : AllOcc) (j : I) := Charge.outside p.1 j (p.2,μ)

theorem on_chart {s c : ℝ} {u : TorusAtlas.Atlas s c} {d : TorusAtlas.State}
    (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hd : TorusAtlas.Ball s u.t d) :
    charge u.t (Chart.canonical b ρ d.2.1 d.2.2) = u.charge d := by
  funext j
  rw [charge,SymbolTest.test_on_chart b ρ hd,neg_neg]

theorem continuous_charge (t : ℝ) : Continuous (charge t) :=
  continuous_pi fun j => (test_continuous t j).neg

theorem charge_bound (t : ℝ) (z : Labels) :
    charge t z ∈ Metric.closedBall (0 : I → ℝ) (∑' i, cutoff t i) := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
    (tsum_nonneg (cutoff_nonneg t))]
  intro j
  rw [charge,norm_neg,Real.norm_eq_abs]
  exact test_bound t j z

/-- A continuous function is bounded on the full range of the clipped reading. -/
def reading (t : ℝ) (g : C(I → ℝ, ℝ)) : Test where
  f z := g (charge t z)
  cont := g.continuous.comp (continuous_charge t)
  bounded := by
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : I → ℝ) (∑' i, cutoff t i)).exists_bound_of_continuousOn
      g.continuous.continuousOn
    exact ⟨M,fun z => (Real.norm_eq_abs _).symm.trans_le (hM _ (charge_bound t z))⟩
  inv j v z := by
    apply congrArg g
    funext m
    exact congrArg Neg.neg (test_invariant t m j v z)

theorem reading_expectation (t : ℝ) (g : C(I → ℝ, ℝ)) (ψ : ℝ → ↥neutral) (h : ℝ) :
    ((reading t g).eval ψ h : ℂ) = ⟪ψ h,(reading t g).op h (ψ h)⟫_ℂ :=
  husimi_eq _ (reading t g).cont.measurable (reading t g).bounded.choose_spec
    (reading t g).inv (ψ h) h

theorem uniform_charge (hb : Controlled K t) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ S in atTop, ∀ z ∈ K, dist (charge t z) (fun j => -drift z S j) < δ := by
  have step (j : I) : ∀ᶠ S in atTop, ∀ z ∈ K, |test t j z - drift z S j| < δ := by
    have hu := tendstoUniformly_tsum (f:=block t j) (cutoff_sum t) (block_bound t j)
    filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hd] with S hS z hz
    have hi (i : Site) : block t j i z = paired z j i := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hb z hz j i)
      rw [block,min_eq_right h₂,max_eq_right h₁]
    simpa only [test,Real.dist_eq,hi,drift_eq] using hS z
  filter_upwards [eventually_all.mpr step] with S hs z hz
  refine (dist_pi_lt_iff hd).mpr fun j => ?_
  rw [charge,dist_neg_neg,Real.dist_eq]
  exact hs j z hz

def radial (g : Band I) (S : Finset Site) : Band (Mode S) where
  f v := g.f fun j => -note S j v
  cont := by
    refine g.cont.comp (f:=fun v j => -note S j v) ?_
    unfold note
    fun_prop
  range _ := g.range _

theorem sampled_tail (g : Band I) (S : Finset Site) {h : ℝ} (hh : 0 ≤ h) (x : ↥neutral) :
    sampled (embed S) (radial g S) h x = mean x (fun μ => g.f (tail (S,h) μ)) := by
  apply mean_congr
  intro μ hm
  apply congrArg g.f
  funext j
  have he := Charge.partition S j μ
  rw [hm,Pi.zero_apply] at he
  simp only [tail,Charge.outside,note_root S j hh,eq_neg_of_add_eq_zero_left he,mul_neg]

#print axioms on_chart
#print axioms continuous_charge
#print axioms charge_bound
#print axioms reading_expectation
#print axioms uniform_charge
#print axioms sampled_tail

end ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
