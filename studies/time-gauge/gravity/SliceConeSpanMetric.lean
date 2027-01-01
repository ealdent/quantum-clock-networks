import SliceConeSpanChord

/-! # The half-chord descends to a translation-invariant distance -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Filter Set ContinuousMeter Endpoint.TwoSite
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

@[simp] theorem chord_self (x : X) : chord x x = 0 := by
  unfold chord
  have h : (fun i => Real.sin ((x i-x i)/2)) = (0:X) := by funext i; simp
  rw [h,norm_zero]

theorem chord_add_left (p x y : X) : chord (p+x) (p+y) = chord x y := by
  simp [chord]

theorem chord_add_right (x y p : X) : chord (x+p) (y+p) = chord x y := by
  rw [add_comm _ p,add_comm y p,chord_add_left]

theorem chord_triangle (x y z : X) : chord x z ≤ chord x y + chord y z := by
  rw [chord,pi_norm_le_iff_of_nonneg (add_nonneg (chord_nonneg _ _) (chord_nonneg _ _))]
  intro i
  rw [Real.norm_eq_abs,show (x i-z i)/2 = (x i-y i)/2 + (y i-z i)/2 by ring,
    Real.sin_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (chord_coord_le x y i))
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (chord_coord_le y z i))

/-- A short displacement changes distance to any third point by at most
the half-chord of that displacement. -/
theorem chord_difference (x y z : X) : |chord x z - chord y z| ≤ chord x y := by
  have h := chord_triangle y x z
  rw [chord_symm y x] at h
  exact abs_le.mpr ⟨by linarith,by linarith [chord_triangle x y z]⟩

theorem chord_zero_iff (x y : X) :
    chord x y = 0 ↔ (periods step).r x y := by
  constructor
  · intro h
    have hn : ¬ SlopeSeparated x y := by rw [← chord_pos_iff,h]; exact lt_irrefl _
    rw [slopeSeparated_iff,not_not] at hn
    choose n hN using hn
    refine ⟨-n,?_⟩
    funext i
    have ht : (∑ j : Fin 3, (-n) j • step j) i = -((n i : ℝ)*(2*π)) := by
      simp [step,Finset.sum_apply,TorusSpace.axis,zsmul_eq_mul]
      ring
    rw [Pi.add_apply,ht,hN i]
    ring
  · rintro ⟨n,rfl⟩
    have hp : Function.Periodic (chord x) (∑ i, n i • step i) := by
      rw [Fin.sum_univ_three]
      exact (((chord_periodic x 0).zsmul (n 0)).add_period
        ((chord_periodic x 1).zsmul (n 1))).add_period ((chord_periodic x 2).zsmul (n 2))
    exact (hp x).trans (chord_self _)

theorem chord_forces {x y : X} {t k : ℝ} (hk : 0 < k)
    (ht : |t| < k * chord x y) : SlopeSeparated x y :=
  chord_pos_iff.mp (pos_of_mul_pos_right ((abs_nonneg t).trans_lt ht) hk.le)

#print axioms chord_add_left
#print axioms chord_triangle
#print axioms chord_difference
#print axioms chord_zero_iff
#print axioms chord_forces

end ADM.Slice.LocalAction.Torus
