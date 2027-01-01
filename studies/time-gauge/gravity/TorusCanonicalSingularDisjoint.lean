import TorusCanonicalSingularMixed
import TorusCanonicalFactor

/-! The obstruction already occurs on bounded neutral rank-one local letters. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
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

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

variable {R : End} {ε : ℝ}

def probe (n : ℕ) : ↥instruments :=
  ⟨clear (wedge n),mem_instruments.mpr
    ⟨_,Singular.clear_supported _,by rw [Singular.clear_sa]; exact Singular.clear_supported _⟩⟩

theorem probe_letter (n : ℕ) :
    (probe n).val = letter (Singular.inside_zero (wedge n))
      (Singular.inside_zero (wedge n)) rfl rfl := Singular.clear_letter _

theorem action_probe (s c t : ℝ) (n : ℕ) :
    ((geometry s c t).action (probe n)).val = witness s c t n :=
  (geometry s c t).action_apply (probe n) (Singular.clear_supported _)

theorem put_probe (s c t : ℝ) (n : ℕ) :
    ((geometry s c t).action.symm (probe n)).val = witness s (-c) (-t) n := by
  rw [(geometry s c t).symm_apply (probe n) (Singular.clear_supported (wedge n))]
  exact (on_inverse (meter_spec s c (wedge n) t) (Finset.Subset.refl _)).symm

theorem closed_probe (s c t : ℝ) (n : ℕ) :
    ((geometry s c t).closed (includeOp (probe n))).val = witness s c t n := by
  rw [Scheme.closed_include,includeOp_val,action_probe]

theorem intertwiner_defect (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ) (R : End) (x : ↥neutral) :
    Tendsto (fun n => (R * clear (wedge n) - witness s c (τ n) n * R) x)
      atTop (𝓝 (R x)) := by
  have h := (R.continuous.tendsto x).comp (wedge_vacates.strong x)
  simpa only [sub_zero] using h.sub (witness_zero s hc τ (R x))

/-- A uniform operator error on all sufficiently remote probes is at least
the norm of the proposed intertwiner. -/
theorem intertwiner_price (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ) (he : 0 ≤ ε)
    (hR : ∀ᶠ n in atTop, ‖R * clear (wedge n) - witness s c (τ n) n * R‖ ≤ ε) :
    ‖R‖ ≤ ε := by
  refine R.opNorm_le_bound he (fun x => le_of_tendsto (intertwiner_defect s hc τ R x).norm ?_)
  filter_upwards [hR] with n hn
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem probe_disjoint (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ)
    (hR : ∀ᶠ n in atTop, R * clear (wedge n) = witness s c (τ n) n * R) :
    R = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine tendsto_nhds_unique ((intertwiner_defect s hc τ R x).congr' ?_) tendsto_const_nhds
  filter_upwards [hR] with n hn
  rw [hn,sub_self]

/-- Even intertwining just the empty-to-empty letters is impossible. -/
theorem letter_disjoint (s : ℝ) (hc : c ≠ 0) (t : ℝ)
    (hR : ∀ S : Finset Site, let P := letter (Singular.inside_zero S) (Singular.inside_zero S) rfl rfl
      R * P = observe (dial s c S t) P * R) : R = 0 := by
  refine probe_disjoint s hc (fun _ => t) (Eventually.of_forall fun n => ?_)
  unfold witness
  rw [Singular.clear_letter]
  exact hR (wedge n)

theorem disjoint (s : ℝ) (hc : c ≠ 0) (t : ℝ)
    (hR : ∀ P : ↥instruments, R * P.val = ((geometry s c t).action P).val * R) : R = 0 := by
  refine probe_disjoint s hc (fun _ => t) (Eventually.of_forall fun n => ?_)
  rw [← action_probe]
  exact hR (probe n)

theorem disjoint_reverse (s : ℝ) (hc : c ≠ 0) (t : ℝ)
    (hR : ∀ P : ↥instruments, R * ((geometry s c t).action P).val = P.val * R) : R = 0 := by
  refine probe_disjoint s (neg_ne_zero.mpr hc) (fun _ => -t) (Eventually.of_forall fun n => ?_)
  have h := hR ((geometry s c t).action.symm (probe n))
  rw [StarAlgEquiv.apply_symm_apply,put_probe] at h
  exact h

theorem closed_disjoint (s : ℝ) (hc : c ≠ 0) (t : ℝ)
    (hR : ∀ P : ↥completed, R * P.val = ((geometry s c t).closed P).val * R) : R = 0 :=
  disjoint s hc t fun P => by simpa only [Scheme.closed_include,includeOp_val] using hR (includeOp P)

#print axioms action_probe
#print axioms put_probe
#print axioms intertwiner_price
#print axioms letter_disjoint
#print axioms disjoint
#print axioms disjoint_reverse
#print axioms closed_disjoint

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
