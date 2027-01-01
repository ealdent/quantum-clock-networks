import GowdyVolumeDriftMass

/-! # A finite set of position thresholds measures the reciprocal-phase drift

When the actual drift and the candidate differ by at least ε, monotonicity
in the reciprocal-phase parameter controls each interval of width ε.
This comparison tests only the two fixed drifts d-ε and d+ε, even for
an unbounded actual drift.
-/
noncomputable section
namespace ADM.Gowdy.VolumeDrift
open History Filter MeasureTheory Set VolumeFlow VolumePack VolumeTight
open ArealFourier (fourier)
open ArealFree (W)
open Weyl (phase)
open VolumeSubtract (mass run)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x y : Kin E} {s t c d k : ℝ}

variable {ε η l : ℝ}

private theorem interval_test (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ ≤ 1)
    (hp : 2*|d+ε|/s < η) (hm : 2*|d-ε|/s < η)
    (hbad : ε ≤ |t/s^2-d|) (a : ℝ)
    (ha : |mass (a+d) (run t x) - mass a x| < η)
    (hb : |mass (a+ε+d) (run t x) - mass (a+ε) x| < η) :
    mass (a+ε) x ≤ mass a x + 2*η := by
  by_cases h : 0 ≤ t/s^2-d
  · rw [abs_of_nonneg h] at hbad
    have ht := test_upper hs hx hn (t := t) (d := d+ε) (by linarith only [hbad]) (a+ε+d)
    rw [show a+ε+d-(d+ε)=a by ring] at ht
    linarith only [ht,hp,(abs_lt.mp hb).1]
  rw [abs_of_neg (lt_of_not_ge h)] at hbad
  have ht := test_lower hs hx hn (t := t) (d := d-ε) (by linarith only [hbad]) (a+d)
  rw [show a+d-(d-ε)=a+ε by ring] at ht
  linarith only [ht,hm,(abs_lt.mp ha).2]

theorem finite_test (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ ≤ 1)
    (hp : 2*|d+ε|/s < η) (hm : 2*|d-ε|/s < η) {N : ℕ}
    (hgap : mass l x + (N:ℝ)*(2*η) < mass (l+N*ε) x)
    (h : ∀ j : ℕ, j ≤ N → |mass (l+j*ε+d) (run t x) - mass (l+j*ε) x| < η) :
    |t/s^2-d| < ε := by
  by_contra! hbad
  have H (j : ℕ) (hj : j ≤ N) : mass (l+j*ε) x ≤ mass l x + (j:ℝ)*(2*η) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have hb := h (j+1) hj
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc l] at hb
      have he := interval_test hs hx hn hp hm hbad (l+j*ε) (h j hj') hb
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc l]
      linarith only [ih hj',he]
  exact (not_lt_of_ge (H N le_rfl)) hgap


#print axioms finite_test
end ADM.Gowdy.VolumeDrift
