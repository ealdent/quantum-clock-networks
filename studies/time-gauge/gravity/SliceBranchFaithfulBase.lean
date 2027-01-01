import SliceBranchBorn

/-! # Every physical sample bin detects every nonzero vector -/
noncomputable section
namespace ADM.Slice.Branch.Faithful
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.AntiWick.Infinite (End)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1300000

variable {K : End} {n : ℕ} {v : Sample.Hilbert}

/-- Excludes endpoint vectors, while allowing either endpoint in the spectrum. -/
def Strict (K : End) : Prop :=
  ∀ v : Sample.Hilbert, v ≠ 0 → |(⟪v,K v⟫_ℂ).re| < ‖v‖^2

theorem apply_ne {A : End} (h : 0 < Sample.ev v A) : A v ≠ 0 := by
  intro hz
  rw [Sample.ev_eq,hz,inner_zero_right,Complex.zero_re] at h
  exact (lt_irrefl _) h

theorem binary_pos (hs : Strict K) (hv : v ≠ 0) :
    0 < Sample.ev v (Sample.yes K) ∧ 0 < Sample.ev v (Sample.no K) := by
  have h : |Sample.ev v K| < ‖v‖^2 := hs v hv
  rw [Sample.yes,Sample.no,Sample.ev_real,Sample.ev_real,map_add,map_sub,Sample.ev_one]
  constructor <;> linarith only [(abs_lt.mp h).1,(abs_lt.mp h).2]

private theorem pow_ne {A : End} (h : ∀ x, x ≠ 0 → A x ≠ 0) (m : ℕ)
    (hv : v ≠ 0) : (A ^ m) v ≠ 0 := by
  induction m with
  | zero => rwa [pow_zero,ContinuousLinearMap.one_apply]
  | succ m ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact h _ ih

/-- The two binary factors, all their powers and their products have trivial kernel.
The numerical coefficient is positive even in the two extreme bins. -/
theorem bin_ne (hs : Strict K) (n : ℕ) (k : Fin (n+1)) (hv : v ≠ 0) :
    Sample.measurement K n k v ≠ 0 := by
  rw [Sample.measurement,Sample.effect,← Nat.cast_smul_eq_nsmul ℂ,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]
  refine smul_ne_zero ?_ (pow_ne (fun _ h => apply_ne (binary_pos hs h).1) _
    (pow_ne (fun _ h => apply_ne (binary_pos hs h).2) _ hv))
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'

theorem bin_pos (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hs : Strict K)
    (n : ℕ) (k : Fin (n+1)) (hv : v ≠ 0) :
    0 < Sample.ev v (Sample.measurement K n k) := by
  have h := (sampleDetector ha hc n).event_sq_le {k} v
  rw [Resolve.Detector.event,Finset.sum_singleton] at h
  exact (pow_pos (norm_pos_iff.mpr (bin_ne hs n k hv)) 2).trans_le h

theorem event_pos (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hs : Strict K)
    {S : Finset (Fin (n+1))} (he : S.Nonempty) (hv : v ≠ 0) :
    0 < Sample.ev v (Sample.event K n S) := by
  rw [Sample.event,map_sum]
  exact Finset.sum_pos (fun k _ => bin_pos ha hc hs n k hv) he

theorem event_compl (K : End) (S : Finset (Fin (n+1))) :
    Sample.event K n Sᶜ = 1 - Sample.event K n S := by
  rw [eq_sub_iff_add_eq,add_comm,Sample.event,Sample.event,Finset.sum_add_sum_compl]
  exact Sample.total K n

theorem event_lt (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hs : Strict K)
    {S : Finset (Fin (n+1))} (he : Sᶜ.Nonempty) (hv : v ≠ 0) :
    Sample.ev v (Sample.event K n S) < ‖v‖^2 := by
  have h := event_pos ha hc hs he hv
  rw [event_compl,map_sub,Sample.ev_one,sub_pos] at h
  exact h

#print axioms bin_ne
#print axioms bin_pos
#print axioms event_pos
#print axioms event_lt
end ADM.Slice.Branch.Faithful
