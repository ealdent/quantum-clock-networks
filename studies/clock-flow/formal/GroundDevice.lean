import ClockFlow.GroundLevel

/-! From static tests to the class of instruments realizable
by an independent stationary apparatus. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I L O : Type*} [Fintype I] [Fintype L] [DecidableEq I]
  {e : I → ℝ} {f : L → ℝ} {G : Obs (L × I)} {v : L → ℂ}

theorem register_charge (a : Across (total e f) (total e f) G) (s : sole G v) :
    Across (total e f) (total e f) (side (port I v)) := by
  obtain ⟨_,p⟩ := single_charge a s
  exact (slice_charge p e).mul (slice_charge p e).adjoint

variable [DecidableEq L]

theorem available [Fintype O] [DecidableEq O]
    (a : Across (total e f) (total e f) G) (s : sole G v) (h : accepted G v) (tag : L → O) :
    Instrument e (table (fibre (partner G (port I v))) tag) := by
  obtain ⟨_,p⟩ := single_charge a s
  exact instrument_of_columns tag (compensated a p) (readout_channel h)

theorem carried_max {R : Obs L} (r : Reversible R) (s : sole G v) :
    sole (rotated R G) (R *ᵥ v) := by
  refine ⟨(move_max r).mpr s.1,fun w m => ?_⟩
  have b : R *ᵥ (Rᴴ *ᵥ w) = w := by rw [mulVec_mulVec,r.2,one_mulVec]
  obtain ⟨c,d⟩ := s.2 _ ((move_max r).mp (by rwa [b]))
  exact ⟨c,by rw [← b,d,mulVec_smul]⟩

variable [Nonempty I] {K : L → Obs I}

omit [DecidableEq L] in
theorem exists_unique (h : Complete K) :
    sole (code (lifted K)) (anchor (Bool × L)) :=
  ⟨anchor_wins (lifted_complete h) (marked K),
   fun w m => ⟨w none,wins_only (lifted_complete h) (marked K) (many h) m⟩⟩

theorem universal (h : Complete K) {R : Obs (Option (Bool × L))} (r : Reversible R) :
    let D := rotated R (code (lifted K))
    ∃ v, sole D v ∧ ∀ M, discardBit (decode D v M) =
      ∑ l, K l * discardBit M * (K l)ᴴ := by
  refine ⟨_,carried_max r (exists_unique h),fun M => ?_⟩
  rw [move_decode r,recover_all h (exists_unique h).1]

end ClockFlow.GroundRelation
