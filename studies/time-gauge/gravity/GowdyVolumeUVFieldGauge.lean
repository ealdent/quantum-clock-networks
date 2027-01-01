import GowdyVolumeUVFieldMeter

/-! # The kinematical reading fails the constraint test and a fixed relational reading has a scalar limit -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

open Coherence (scalarTest Test)
variable {X Y : Book}


variable {t : ℝ} (D : Dynamics State)

theorem clock_transport (t : ℝ) (X : Book) :
    ∀ᵐ b : ℝ, D.W t (clock X) b = ((point (b-t)).re:ℂ) • D.W t X b := by
  filter_upwards [D.W_ae t (clock X),D.W_ae t X,
    (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae (clock_ae X)]
    with b h g l
  rw [h,g,l,map_smul]

/-- Even commutation on a single vector fails for a nontrivial translation,
unless the vector itself is zero. The propagation is arbitrary. -/
theorem clock_gauge_iff (t : ℝ) (X : Book) :
    D.W t (clock X) = clock (D.W t X) ↔ t = 0 ∨ X = 0 := by
  constructor
  · intro h
    by_cases ht : t = 0
    · exact Or.inl ht
    right
    apply (D.W t).injective
    rw [map_zero]
    apply Lp.ext
    filter_upwards [clock_transport D t X,clock_ae (D.W t X),
      Lp.coeFn_zero State 2 (volume : Measure ℝ)] with b g l z
    rw [h,l] at g
    rw [z,Pi.zero_apply]
    have hn : ((point b).re:ℂ) - ((point (b-t)).re:ℂ) ≠ 0 := by
      intro e
      have e' := response_strict.injective (Complex.ofReal_injective (sub_eq_zero.mp e))
      exact ht (by linarith)
    exact (smul_eq_zero.mp (show (((point b).re:ℂ)-((point (b-t)).re:ℂ)) • D.W t X b = 0 by
      rw [sub_smul,g,sub_self])).resolve_left hn
  · rintro (rfl | rfl)
    · rw [D.W_zero,D.W_zero]
    · simp

theorem no_gauge_invariance (ht : t ≠ 0) (hX : X ≠ 0) :
    ∃ n Y, D.W t (meter n Y) ≠ meter n (D.W t Y) := by
  by_contra! h
  have he : Compatible (D.W t).toLinearIsometry.toContinuousLinearMap := h
  exact hX (((clock_gauge_iff D t X).mp (he.clock X)).resolve_left ht)

/-- Transporting a finite meter mean from a *specified* reading is invariant. -/
theorem fixed_commutes (a t : ℝ) (N : ℕ) (X : Book) :
    D.lifted a (Binary.mean (observable a) N) (D.W t X) =
      D.W t (D.lifted a (Binary.mean (observable a) N) X) :=
  D.lifted_commutes _ _ _ _

/-- Its limit on the group-averaged space gives the chosen label on every state. -/
theorem fixed_limit (a : ℝ) (z : D.Reduced) :
    Tendsto (fun N => D.observable a (Binary.mean (observable a) N) z) atTop
      (𝓝 (((point a).re:ℂ) • z)) := by
  have h := (D.read a).symm.continuous.continuousAt.tendsto.comp (slice_mean a (D.read a z))
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply] at h
  exact h

theorem fixed_law (a : ℝ) (z : D.Reduced) :
    ∀ᵐ ω ∂law a (D.read a z), decoder ω = a := decode a _

#print axioms clock_transport
#print axioms clock_gauge_iff
#print axioms no_gauge_invariance
#print axioms fixed_commutes
#print axioms fixed_limit
#print axioms fixed_law

end ADM.Gowdy.VolumeUV.Field
