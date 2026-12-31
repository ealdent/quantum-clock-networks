import TorusQuadraticSingularSignal
import TorusQuadraticSequence
import TorusCanonicalSupport
import TorusGravitonTime

/-! # The axial pointer belongs to the physical finite-region algebra -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Pointer
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Pair.Sample (signal)
open Sequence (origin)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n : ℕ}

private theorem finite_sum (A B : Finset Site) (f : Site → End)
    (hf : ∀ i ∈ B, Supported A (f i)) : Supported A (∑ i ∈ B, f i) := by
  classical
  induction B using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_supported _
  | @insert i B hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem reader_supported (n : ℕ) : Supported (Pair.band n) (Pair.reader n) := by
  unfold Pair.reader Pair.quadrature
  apply Supported.scale
  apply Supported.add
  · unfold Pair.collective
    apply Supported.scale
    apply finite_sum
    exact fun i hi => (Singular.down_supported i n).mono (Finset.singleton_subset_iff.mpr hi)
  rw [Pair.collective,map_smulₛₗ,map_sum]
  apply Supported.scale
  apply finite_sum
  intro i hi
  have h := (Singular.down_star_supported i n).mono (Finset.singleton_subset_iff.mpr hi)
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  exact h

/-- The real part of the average of the lowering probes across the axial
band. Its definition uses no time, Planck parameter or input vector. -/
def read (n : ℕ) : instruments :=
  ⟨Pair.reader n,mem_instruments.mpr
    ⟨Pair.band n,reader_supported n,by rw [(Pair.reader_sa n).star_eq]; exact reader_supported n⟩⟩

@[simp] theorem read_val (n : ℕ) : (read n).val = Pair.reader n := rfl

theorem norm_read (n : ℕ) : ‖read n‖ ≤ 1 := Pair.reader_norm n

theorem norm_read_val (n : ℕ) : ‖(read n).val‖ ≤ 1 := Pair.reader_norm n

@[simp] theorem star_read (n : ℕ) : star (read n) = read n :=
  Subtype.ext (Pair.reader_sa n).star_eq

theorem read_sa (n : ℕ) : IsSelfAdjoint (read n).val := Pair.reader_sa n

theorem supported (n : ℕ) : Supported (Pair.band n) (read n).val ∧
    Supported (Pair.band n) (star (read n).val) :=
  ⟨reader_supported n,by rw [(read_sa n).star_eq]; exact reader_supported n⟩

theorem vacates : Singular.Vacates Pair.band := by
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (siteFreq i))]
    with n hn h using (Pair.band_freq h).1.not_gt hn

theorem far (A : Finset Site) :
    ∀ᶠ n : ℕ in atTop, Disjoint A (Pair.band n) ∧ Supported (Pair.band n) (read n).val ∧
      Supported (Pair.band n) (star (read n).val) := by
  filter_upwards [vacates.avoids A] with n hn using ⟨hn,supported n⟩

theorem central {P : End} (hp : Supported A P) :
    ∀ᶠ n : ℕ in atTop, Commute P (read n).val := by
  filter_upwards [far A] with n hn using Canonical.separate hp hn.2.1 hn.1

theorem evolved_central (w : Window u a) {P : End} (hp : Supported A P) :
    ∀ᶠ n : ℕ in atTop, ∀ r t : Reading a, Commute P (dynamics w r t (read n)).val := by
  filter_upwards [far A] with n hn r t
  exact Canonical.separate hp (evolveOp_support w r t _ hn.2.1) hn.1

#print axioms reader_supported
#print axioms norm_read
#print axioms star_read
#print axioms far
#print axioms central
#print axioms evolved_central
end ADM.Quantum.Osgood.Quadratic.Pointer
