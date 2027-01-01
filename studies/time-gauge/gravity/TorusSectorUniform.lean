import TorusSectorMatch

/-! # Uniform recovery by a single continuous constraint test -/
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

open SymbolTest (test test_bound test_continuous test_invariant cutoff cutoff_sum block block_bound)

variable (t : ℝ) (j : I) (q : ℝ)

/-- The signs are those of the omitted charge. -/
def miss : Test where
  f z := min 1 |test t j z + q|
  cont := continuous_const.min ((test_continuous t j).add continuous_const).abs
  bounded := ⟨1,fun z => (abs_of_nonneg (le_min zero_le_one (abs_nonneg _))).trans_le
    (min_le_left _ _)⟩
  inv m v z := by dsimp only; rw [test_invariant t j m v z]

theorem miss_nonneg (z : Labels) : 0 ≤ (miss t j q).f z :=
  le_min zero_le_one (abs_nonneg _)

theorem miss_zero (z : Labels) : (miss t j q).f z = 0 ↔ test t j z = -q := by
  change min 1 |test t j z + q| = 0 ↔ _
  constructor
  · intro he
    by_contra hn
    have h1 : test t j z + q ≠ 0 := mt eq_neg_of_add_eq_zero_left hn
    exact (lt_min zero_lt_one (abs_pos.mpr h1)).ne' he
  · intro he
    rw [he,neg_add_cancel,abs_zero,min_eq_right zero_le_one]

def Controlled (K : Set Labels) (t : ℝ) : Prop :=
  ∀ z ∈ K, ∀ j i, |paired z j i| ≤ cutoff t i

theorem uniform (hb : Controlled K t) :
    ∀ ε > 0, ∀ᶠ S in atTop, ∀ z ∈ K, |(finite j q S).f z - (miss t j q).f z| < ε := by
  have hu := tendstoUniformly_tsum (f:=block t j) (cutoff_sum t) (block_bound t j)
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε he] with S hS
  intro z hz
  have hi (i : Site) : block t j i z = paired z j i := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hb z hz j i)
    rw [block,min_eq_right h2,max_eq_right h1]
  have hs := hS z
  simp only [Real.dist_eq,hi] at hs
  rw [abs_sub_comm,← drift_eq] at hs
  change |(min 1 |drift z S j + q|) - (min 1 |test t j z + q|)| < ε
  refine lt_of_le_of_lt (abs_min_sub_min_le_max _ _ _ _) (max_lt ?_ ?_)
  · rwa [sub_self,abs_zero]
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans_lt ?_
    rw [add_sub_add_right_eq_sub]
    simpa only [test,hi] using hs

theorem meter_iff (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ) :
    Escaped ψ j q ↔ Tendsto ((miss t j q).eval ψ) (𝓝[>] 0) (𝓝 0) := by
  rw [finite_iff j q hc hp,← parameter_iff]
  exact transfer_iff (hp.matching (finite j q) (miss t j q) (uniform t j q hb))

#print axioms miss_zero
#print axioms uniform
#print axioms meter_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
