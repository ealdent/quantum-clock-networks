import GowdyMeasureBorn
import GowdyProductSchur
import GowdyWeylEvolution
import GowdyUV

/-! # A direct implementation criterion for the polarized vacuum real tower

Only covariance on local Weyl operators is required of the implementing
unitary. It need not be postulated to be a tensor product, or even a
limit of local transformations. -/
noncomputable section
namespace ADM.Gowdy.Fock
open Weyl Product UV Position
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

abbrev Sector := Space Position.h

def vacuumKet : Sector := ket (reference Position.h)

theorem unit : ‖vacuumKet‖ = 1 := reference_norm _

def Local (i : ℕ) (q p : ℝ) : Op Sector := site Position.h i (W q p)

def Covariant (m : ℕ → Step) (R : Op Sector) : Prop :=
  ∀ i q p x, R (Local i q p x) =
    Local i ((m i).top q p) ((m i).bot q p) (R x)

variable (m : ℕ → Step) (hm : ∀ i, (m i).det = 1)

def plane (i : ℕ) : Op H := U (m i) (hm i)

theorem overlap_eq (i : ℕ) :
    ⟪Position.h.val,plane m hm i Position.h.val⟫_ℂ = (weight (m i) : ℂ) :=
  vacuum_positive _ _

theorem restriction (hb : Summable (fun i => ‖(m i).beta‖^2)) :
    Restricted Position.h (plane m hm) :=
  Restricted.of_overlap (fun i => weight (m i)) (overlap_eq m hm)
    (fun i => (weight_pos _ (hm i)).le) ((deficit_iff m hm).mpr hb)

theorem implement_covariant (hp : Restricted Position.h (plane m hm)) :
    Covariant m (implement Position.h (plane m hm) hp) := fun i q p =>
  implement_site _ _ _ i _ _ (covariance _ (hm i) q p)

include hm in
theorem criterion :
    (∃ R : Op Sector, Covariant m R) ↔ Summable (fun i => ‖(m i).beta‖^2) := by
  constructor
  · rintro ⟨R,hR⟩
    have hw : Product.Implements Position.h (plane m hm) R :=
      of_weyl _ _ _ W schur_bounded fun i q p =>
        ⟨W ((m i).top q p) ((m i).bot q p),covariance _ (hm i) q p,hR i q p⟩
    exact (deficit_iff m hm).mp
      ((implementable_iff_real _ _ _ (overlap_eq m hm) (fun i =>
        (weight_pos _ (hm i)).le)).mp ⟨R,hw⟩)
  · intro hb
    exact ⟨_,implement_covariant m hm (restriction m hm hb)⟩

theorem comparison {ρ : ℝ} (hρ : 0 < ρ) (s t : Time) :
    (∃ R : Op Sector, Covariant (fun i => scaled (freq i) s t) R) ∧
    ((∃ R : Op Sector, Covariant (fun i => raw ρ (freq i) s t) R) ↔ s = t) := by
  rw [criterion _ (fun i => scaled_det (freq_pos i) s.property t.property),
      criterion _ (fun i => raw_det hρ (freq_pos i) s.property t.property)]
  exact ⟨scaled_square s.property t.property,
    (raw_square_iff hρ s.property t.property).trans Subtype.val_inj⟩

#print axioms restriction
#print axioms implement_covariant
#print axioms criterion
#print axioms comparison
end ADM.Gowdy.Fock
