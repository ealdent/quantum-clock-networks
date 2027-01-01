import SliceHorizonReliable

/-! # Matching two-hypothesis clock measurements by pulse control -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
variable {V : R}

/-- One smearing and one reference work at every sufficiently late
    epoch for any pairwise comparison. Strength and phase are tuned
    to the pair, and counted separately from the menu choice. -/
theorem coherent_upper (hc : 0 < hubble c) (k : Spacelike V) :
    ∃ s : Menu c, ∀ᶠ t in atTop, ∀ u > 0, ∀ m : ℕ,
      (π * size c t ≤ 2 * sensitivity * m^2 * lag c u →
        ∃ w v : Word, ∃ a : ℝ, Closed w v ∧ w.length = 2*m ∧ v.length = 2*m ∧
          Reliable hc k s t u w v a) ∧
      (π * size c t ≤ 4 * sensitivity * m^2 * lag c u →
        ∃ w v : Word, ∃ a : ℝ, Reversible w v (4*m) ∧ Reliable hc k s t u w v a) ∧
      (π * size c t ≤ 16 * sensitivity * m * lag c u →
        ∃ w v : Word, ∃ a : ℝ, Reversible w v (8*m+4) ∧ w.confined 1 ∧ v.confined 1 ∧
          Reliable hc k s t u w v a) := by
  obtain ⟨s,hs⟩ := signal_visible hc
  refine ⟨s,?_⟩
  filter_upwards [hs] with t ht
  intro u hu m
  have h := ht u hu
  refine ⟨?_,?_,?_⟩
  · intro hcost
    rw [← le_div_iff₀ (size_pos c t),mul_div_assoc] at hcost
    have he : π ≤ m^2 * |signal c t s - signal c (t+u) s| := by
      linarith only [hcost,mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ))]
    obtain ⟨w,v,a,hp,ha,hb,hl,hr⟩ := attain m (signal c t s) (signal c (t+u) s)
    have hg := (visibility_one (Real.pi_pos.le.trans he)).mpr he
    rw [hg] at hl hr
    exact ⟨w,v,a,hp,ha,hb,(reliable_iff hc k s t u hp a).mpr
      ⟨hl.trans (by norm_num),hr.trans (by norm_num)⟩⟩
  · intro hcost
    rw [← le_div_iff₀ (size_pos c t),mul_div_assoc] at hcost
    have he : π ≤ 2*m^2 * |signal c t s - signal c (t+u) s| := by
      linarith only [hcost,mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ))]
    obtain ⟨w,v,a,hp,hl,hr⟩ := restore_free m he
    exact ⟨w,v,a,hp,(reliable_iff hc k s t u (together hp.left hp.right) a).mpr ⟨hl,hr⟩⟩
  intro hcost
  rw [← le_div_iff₀ (size_pos c t),mul_div_assoc] at hcost
  have he : π ≤ 8*m * |signal c t s - signal c (t+u) s| := by
    linarith only [hcost,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)]
  obtain ⟨w,v,a,hp,ha,hb,hl,hr⟩ := restore_confined m he
  exact ⟨w,v,a,hp,ha,hb,
    (reliable_iff hc k s t u (together hp.left hp.right) a).mpr ⟨hl,hr⟩⟩
#print axioms coherent_upper

end ADM.Slice.GraphFlux.ProperNormal.Horizon
