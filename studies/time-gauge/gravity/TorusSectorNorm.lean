import TorusSectorChart

/-! # Exact semiclassical norm bounds on any prescribed support -/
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

variable (F : Test)

def Test.square : Test where
  f z := |F.f z|^2
  cont := F.cont.abs.pow 2
  bounded := by
    obtain ⟨M,hM⟩ := F.bounded
    exact ⟨M^2,fun z => (abs_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hM z) 2)⟩
  inv j v z := by dsimp only; rw [F.inv j v z]

def Test.op (h : ℝ) : End :=
  observable F.f F.cont.measurable F.bounded.choose_spec F.inv h

theorem Test.square_bound (h : ℝ) (ψ : ℝ → ↥neutral) :
    ‖F.op h (ψ h)‖^2 ≤ F.square.eval ψ h :=
  operator_square _ (scaled_measurable F.cont.measurable h)
    (scaled_bound F.bounded.choose_spec h) (ψ h).val

theorem Supported.norm (hp : Supported K ψ) (hC : 0 ≤ C) (hf : ∀ z ∈ K, |F.f z| ≤ C)
    {r : ℝ} (hr : C < r) : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖F.op h (ψ h)‖ < r := by
  have h1 : ∀ z ∈ K, F.square.f z ≤ C^2 :=
    fun z hz => pow_le_pow_left₀ (abs_nonneg _) (hf z hz) 2
  have h2 : C^2 < r^2 := by nlinarith
  filter_upwards [hp.upper _ _ h1 _ h2] with h hh
  exact lt_of_pow_lt_pow_left₀ 2 (hC.trans hr.le) ((F.square_bound h ψ).trans_lt hh)

theorem exact_bound (hC : 0 ≤ C) :
    (∀ z ∈ K, |F.f z| ≤ C) ↔
    ∀ ψ : ℝ → ↥neutral, Supported K ψ →
      ∀ r > C, ∀ᶠ h in 𝓝[>] (0:ℝ), ‖F.op h (ψ h)‖ < r := by
  refine ⟨fun hf _ hp _ hr => hp.norm F hC hf hr,fun hg z hz => ?_⟩
  obtain ⟨ψ,hp⟩ := exists_localized z
  have ht := hp.husimi_limit F.f F.cont.measurable F.bounded.choose_spec F.inv F.cont.continuousAt
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := exists_between hn
  have ht' : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,h1,h2⟩ := (ht'.and
    ((hg ψ (of_localized hz hp) r hr).and (ht.abs.eventually (lt_mem_nhds hr')))).exists
  have hu := norm_inner_le_norm (𝕜:=ℂ) (ψ h) (F.op h (ψ h))
  rw [Test.op,← husimi_eq,Complex.norm_real,Real.norm_eq_abs,hp.unit h hh,one_mul] at hu
  exact (h2.trans_le hu).not_ge h1.le

#print axioms Test.square_bound
#print axioms Supported.norm
#print axioms exact_bound

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
