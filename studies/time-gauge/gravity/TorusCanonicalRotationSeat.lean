import TorusCanonicalRotationFree

/-! Every signed occupation has one actual neutral image under every
reserve scheme. Its support in the wave-pair alphabet is finite. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {i : Site} {j : AllMode} {μ : AllOcc} {x : Space} {θ φ : Site → ℝ}
  {s c t : ℝ} {A : Finset Site}
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (toAmbient incl slots allSlots WaveMode total)
open ADM.Slice.Tidal.Fock.Lift (Scheme Reserve dynamics)
open ADM.Slice.WaveSharp (phase phase_norm phase_add)
variable {E : Scheme}

variable {R : ℕ} {μs : Multiset WaveMode}
open ADM.Slice.WaveSharp (Momentum)
open AntiWick.Infinite (momentum)

/-- Reindex the physical occupation produced by the reserve, including
all of its carriers, as a multiset of signed wave slots. -/
def encoded (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) : Multiset WaveMode :=
  Classical.choose ((Fock.slots_range (E R (slots μ))).mpr
    (fun h => (Fock.slots_range (slots μ)).mp ⟨μ,rfl⟩ ((J.zero R _).mp h)))

theorem encoded_slots (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) :
    slots (encoded J R μ) = E R (slots μ) :=
  Classical.choose_spec ((Fock.slots_range (E R (slots μ))).mpr
    (fun h => (Fock.slots_range (slots μ)).mp ⟨μ,rfl⟩ ((J.zero R _).mp h)))

def occupation (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) : AllOcc :=
  allSlots (encoded J R μ)

theorem occupation_charge (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) :
    momentum (occupation J R μ) = 0 := by
  rw [occupation,← Fock.slots_chargeless,encoded_slots,J.charge]

theorem occupation_count (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) :
    (occupation J R μ).card = μ.card + E.extra R := by
  have h := congrArg Multiset.card (encoded_slots J R μ)
  rw [J.count] at h
  simpa only [occupation,Fock.slots,Fock.allSlots,Multiset.card_map] using h

def sites (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) : Finset Site :=
  (encoded J R μ).toFinset.image Prod.fst

theorem occupation_inside (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode)
    (hA : sites J R μ ⊆ A) : Inside A (occupation J R μ) := by
  intro j hj
  obtain ⟨⟨i,d⟩,hi,rfl⟩ := Multiset.mem_map.mp hj
  exact ⟨i,hA (Finset.mem_image.mpr ⟨(i,d),Multiset.mem_toFinset.mpr hi,rfl⟩),d,rfl⟩

private theorem occupation_basis (σ τ : Fock.Occ) :
    basis Momentum σ τ = if τ = σ then 1 else 0 := by
  rw [← basis_left,orthonormal_iff_ite.mp (basis Momentum).orthonormal]

theorem seat_ket (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) :
    J.seat R (Fock.tower (basis WaveMode μ)) =
      Fock.tower (basis WaveMode (encoded J R μ)) := by
  refine Fock.incl.injective (lp.ext (funext fun τ => ?_))
  rw [Fock.tower_basis,encoded_slots,occupation_basis]
  by_cases hτ : τ ∈ Set.range (E R)
  · obtain ⟨σ,rfl⟩ := hτ
    rw [J.seat_coeff,Fock.tower_basis,occupation_basis]
    simp only [(J.inj R).eq_iff]
  rw [J.seat_zero _ _ hτ,if_neg (fun h => hτ ⟨_,h.symm⟩)]

theorem physical_ket (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) :
    J.physical R (Fock.tower (basis WaveMode μ)) =
      AntiWick.Infinite.ket (occupation J R μ) (occupation_charge J R μ) := by
  apply Subtype.ext
  rw [J.physical_val,seat_ket,tower_ket]
  rfl

theorem rotate_carrier_phase (s c t : ℝ) (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode)
    (hA : sites J R μ ⊆ A) :
    rotate (only A (wave s c t)) (J.physical R (Fock.tower (basis WaveMode μ))).val =
      phase (-(total (E R (slots μ)) * elapsed s c t)) •
        (J.physical R (Fock.tower (basis WaveMode μ))).val := by
  rw [J.physical_val,seat_ket,tower_ket,
    rotate_wave_basis s c t _ (occupation_inside J R μ hA),encoded_slots]

theorem rotate_carrier_free (s c t : ℝ) (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode)
    (hA : sites J R μ ⊆ A) :
    phase (E.fee R * elapsed s c t) •
      rotate (only A (wave s c t)) (J.physical R (Fock.tower (basis WaveMode μ))).val =
      (J.physical R (dynamics E R (elapsed s c t) (Fock.tower (basis WaveMode μ)))).val := by
  rw [← rotate_physical,J.physical_val,seat_ket,tower_ket,
    only_basis (μ:=allSlots (encoded J R μ)) _ (occupation_inside J R μ hA)]

#print axioms occupation_charge
#print axioms occupation_count
#print axioms occupation_inside
#print axioms physical_ket
#print axioms rotate_carrier_phase
#print axioms rotate_carrier_free
end ADM.Quantum.Osgood.Quadratic.Canonical
