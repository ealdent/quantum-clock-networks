import GowdyVolumeSitesNormalize
import GowdyVolumeSitesCommute
import GowdyVolumeSitesSize

/-! # Full-space commutator bounds uniform in the number of sites

The constants depend only on the fixed rotor parameters and an upper
bound on log area. All operators act before restriction to cyclic
invariants. In particular, the second test operator need not be local,
symmetric or invariant.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeInfluence (comm Rate)

def waveBound (m : ℕ) (δ η hbar h : ℝ) :=
  let K := size m δ η hbar
  8*K*cellBound K h

def forceBound (m : ℕ) (δ η hbar h : ℝ) :=
  let K := size m δ η hbar
  8*K*(K + cellBound K h)

theorem bounds_nonneg (m : ℕ) (δ η hbar h : ℝ) :
    0 ≤ waveBound m δ η hbar h ∧ 0 ≤ forceBound m δ η hbar h := by
  have hK : 0 ≤ size m δ η hbar := le_trans zero_le_one (one_le_size _ _ _ _)
  have hC := cellBound_nonneg hK h
  dsimp only [waveBound,forceBound]
  constructor <;> positivity

private theorem operator_bounds {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} [NeZero N] {K t h : ℝ} {G : ZMod N × Fin 7 → E →L[ℂ] E}
    (hK : 1 ≤ K) (hn : ∀ i, ‖G i‖ ≤ K) (hc : Distant G) (ht : t ≤ h) :
    (∀ i, ‖comm (G i) (∑ j, scaledCell G t j)‖ ≤ 8*K*cellBound K h) ∧
    Rate G (∑ j, hamCell G t j) (8*K*(K+cellBound K h)) := by
  refine ⟨(scaledControl G K ht).bound hK hn hc,?_⟩
  intro Y d hd hY i
  exact ((hamControl G K ht).force hK hn hc hd hY i).error

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

theorem Valid.estimates (hQ : Valid N m δ η hbar Q) {t h : ℝ} (ht : t ≤ h) :
    (∀ i, ‖comm (F i) ((N:ℝ)⁻¹ • C A t)‖ ≤ waveBound m δ η hbar h) ∧
    Rate F (ham (model A) (N:ℝ) t) (forceBound m δ η hbar h) := by
  rw [C_sum (Q := Q),ham_sum (Q := Q)]
  exact operator_bounds (one_le_size _ _ _ _) hQ.size_bound hQ.distant ht

theorem bounds (m : ℕ) [NeZero m] (δ η hbar h : ℝ) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      ∀ (N : ℕ) [NeZero N] (Q : ZMod N → SiteOp N m), Valid N m δ η hbar Q →
      ∀ t : ℝ, t ≤ h →
        (∀ i, ‖comm (X N m δ η hbar Q i) ((N:ℝ)⁻¹ • C (lattice N m δ η hbar) t)‖ ≤ B) ∧
        Rate (X N m δ η hbar Q) (ham (model (lattice N m δ η hbar)) (N:ℝ) t) L :=
  ⟨waveBound m δ η hbar h,forceBound m δ η hbar h,
    (bounds_nonneg m δ η hbar h).1,(bounds_nonneg m δ η hbar h).2,
    fun _ _ _ hQ _ ht => hQ.estimates ht⟩


#print axioms waveBound
#print axioms forceBound
#print axioms bounds_nonneg
#print axioms Valid.estimates
#print axioms bounds
end ADM.Gowdy.VolumeSites
