import SliceWeylCorrectBand

/-! # Select one family, increasing both accuracy and bandwidth within the energy budget. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve.Diagonal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

private def listing : ℕ → Occ := (exists_surjective_nat Occ).choose

/-- The extra enumeration covers even lists containing a zero-frequency entry.
Only the radiative part is used as a physical band. -/
def sample (n : ℕ) := band n ∪ (Finset.range n).image listing

theorem covers (μ : Occ) : ∀ᶠ n : ℕ in atTop, μ ∈ sample n := by
  obtain ⟨i,rfl⟩ := (exists_surjective_nat Occ).choose_spec μ
  filter_upwards [eventually_gt_atTop i] with n hn
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem listing (Finset.mem_range.mpr hn))

def family (n : ℕ) := adjusted (4*n) (alphabet (sample n))

theorem valid (n : ℕ) : Lift.Reserve (family n) := scheme _ _

def good (R n : ℕ) : Prop :=
  ∀ μ ∈ sample n,
    total (family n R μ) ≤ (R:ℝ)^2 ∧
    (R:ℝ)^(4*n) * |Lift.relative (family n) R μ - total μ| ≤ 1

theorem attainable (n : ℕ) : ∀ᶠ R : ℕ in atTop, good R n := by
  obtain ⟨C,hC,hC'⟩ := basePad_bound (4*n) (alphabet (sample n))
  refine (eventually_all_finset (sample n)).mpr fun μ hμ => ?_
  have h := (valid n).limit μ
  have hu := h.eventually (gt_mem_nhds (show total μ < total μ+1 by linarith))
  have hb := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (7 + C + total μ))
  filter_upwards [hu,hb,eventually_ge_atTop 1,
    eventually_entry (4*n) (sample n) zero_lt_one] with R hr hp hr' ha
  refine ⟨?_,(ha μ hμ).le⟩
  change total (family n R μ) - (6 * (R:ℝ) + basePad (4*n) R (alphabet (sample n))) <
    total μ + 1 at hr
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hr'
  change 7+C+total μ ≤ (R:ℝ) at hp
  nlinarith [hC' R hr',total_nonneg μ]

open scoped Classical in
def stage (R : ℕ) := Nat.findGreatest (good R) R

theorem growing : Tendsto stage atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop n,attainable n] with R hr ha
  exact Nat.le_findGreatest hr ha

theorem selected : ∀ᶠ R : ℕ in atTop, good R (stage R) := by
  classical
  filter_upwards [attainable 0] with R hr
  exact Nat.findGreatest_spec (Nat.zero_le R) hr

#print axioms covers
#print axioms valid
#print axioms attainable
#print axioms growing
#print axioms selected

end Tidal.Fock.Reserve.Diagonal

end ADM.Slice
