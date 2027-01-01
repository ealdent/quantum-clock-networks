import TorusChargeLawRead

/-! # Matching the full occupation vector law to the coherent measurement -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
open Filter Set TorusSpace Sector
open LatticeCharge (Site)
open TorusAtlas.Clip.Defect
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {t : ℝ}

def average (g : (I → ℝ) → ℝ) (ψ : ℝ → ↥neutral) (p : Finset Site × ℝ) :=
  mean (ψ p.2) fun μ => g (tail p μ)

theorem band_recovery (g : Band I) (hc : IsCompact K) (hb : Controlled K t)
    (hp : Supported K ψ) :
    Tendsto (fun p => (reading t ⟨g.f,g.cont⟩).eval ψ p.2 - average g.f ψ p)
      limitFilter (𝓝 0) := by
  let F := fun S => (radial g S).read (embed S)
  have hm := hp.matching F (reading t ⟨g.f,g.cont⟩) (by
    intro ε he
    have hu := (hc.image (continuous_charge t)).uniformContinuousAt_of_continuousAt
      g.f (fun _ _ => g.cont.continuousAt) (Metric.dist_mem_uniformity he)
    obtain ⟨δ,hd,hδ⟩ := Metric.mem_uniformity_dist.mp hu
    filter_upwards [uniform_charge hb δ hd] with S hS z hz
    rw [abs_sub_comm,← Real.dist_eq]
    exact hδ (hS z hz) (mem_image_of_mem _ hz))
  have hf := by_sections (f:=fun S h => (F S).eval ψ h - average g.f ψ (S,h)) (by
    intro S
    refine (radial_limit (embed S) (radial g S) hc hp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [sampled_tail g S (le_of_lt hh)]
    rfl)
  rw [← sub_self (0 : ℝ)]
  refine (hf.sub hm).congr fun p => ?_
  exact sub_sub_sub_cancel_left _ _ _

private theorem rescale (g : C(I → ℝ, ℝ)) (v : Band I) (M : ℝ)
    (he : ∀ q, g q = M - 2*M*v.f q) (p : Finset Site × ℝ) (hu : ‖ψ p.2‖ = 1) :
    (reading t g).eval ψ p.2 - average g ψ p =
    -(2*M) * ((reading t ⟨v.f,v.cont⟩).eval ψ p.2 - average v.f ψ p) := by
  let const : Test := ⟨fun _ => M,continuous_const,⟨|M|,fun _ => le_rfl⟩,fun _ _ _ => rfl⟩
  have hl : (reading t g).eval ψ p.2 =
      (const.deduct (reading t ⟨v.f,v.cont⟩) (2*M)).eval ψ p.2 := by
    exact congrArg (husimi (ψ p.2) p.2) (funext fun z => he (charge t z))
  have hm : const.eval ψ p.2 = M := by
    simp only [Test.eval,husimi,const,integral_const_mul,resolution_sq,Submodule.norm_coe,
      hu,one_pow,mul_one]
  have hr : average g ψ p = M - 2*M*average v.f ψ p := by
    have h := ((total hu).mul_right M).sub
      ((mean_hasSum (ψ p.2) (f:=fun μ => v.f (tail p μ)) fun μ => v.range _).mul_left (2*M))
    rw [one_mul] at h
    refine HasSum.tsum_eq (h.congr_fun fun μ => ?_)
    simp only [he]
    ring
  rw [hl,Test.eval_deduct,hm,hr]
  ring

/-- The ordered limit first fixes a sufficiently large section, then takes small positive h. -/
theorem recovery (g : C(I → ℝ, ℝ)) (hg : ∃ C, ∀ q, |g q| ≤ C)
    (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ) :
    Tendsto (fun p => (reading t g).eval ψ p.2 - average g ψ p) limitFilter (𝓝 0) := by
  obtain ⟨C,hC⟩ := hg
  let M := |C| + 1
  have hM : 0 < M := by unfold M; positivity
  let v : Band I := {
    f := fun q => (M - g q)/(2*M)
    cont := by fun_prop
    range := fun q => by
      obtain ⟨h₁,h₂⟩ := abs_le.mp ((hC q).trans ((le_abs_self C).trans
        (show |C| ≤ M from le_add_of_nonneg_right zero_le_one)))
      exact ⟨div_nonneg (sub_nonneg.mpr h₂) (by positivity),
        (div_le_iff₀ (by positivity : 0 < 2*M)).mpr (by linarith)⟩ }
  have he (q : I → ℝ) : g q = M - 2*M*v.f q := by
    dsimp only [v]
    rw [mul_div_cancel₀ _ (by positivity),sub_sub_cancel]
  have ht := (band_recovery v hc hb hp).const_mul (-(2*M))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [small_h.eventually self_mem_nhdsWithin] with p hh
  exact (rescale g v M he p (hp.unit p.2 hh)).symm

#print axioms band_recovery
#print axioms recovery

end ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
