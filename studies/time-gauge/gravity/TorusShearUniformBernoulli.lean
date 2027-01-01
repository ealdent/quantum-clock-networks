import TorusCanonicalTesting

/-! # A parity test on the full finite record, including a converse -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Counter
open Set Trials
variable {N : ℕ} {q z η e : ℝ}

def binary (q : ℝ) (i : Bool) := if i then q else 1-q

def detects (η : ℝ) (a : Record Bool N) := η/8 < |empirical a true - 1/2|

/-- The randomized decision d codes the chance to report coherence on
each record, including its ordering. -/
def acceptance (q : ℝ) (d : Record Bool N → ℝ) :=
  ∑ a, weight (binary q) a * d a

theorem binary_total (q : ℝ) : ∑ i, binary q i = 1 := by
  simp only [Fintype.sum_bool,binary,if_true,Bool.false_eq_true,if_false]
  ring

theorem binary_pos (hq : q ∈ Icc (0:ℝ) 1) (i : Bool) : 0 ≤ binary q i := by
  cases i
  · exact sub_nonneg.mpr hq.2
  · exact hq.1

private theorem tails (hq : q ∈ Icc (0:ℝ) 1) (hη : 0 < η)
    (he : 0 < e) (hn : 0 < N) (hN : Real.log (4/e) ≤ 2*(N:ℝ)*(η/16)^2)
    {bad : Record Bool N → Prop}
    (hs : ∀ a, |empirical a true - q| < η/16 → ¬ bad a) :
    risk (binary q) bad ≤ e := by
  apply hoeffding_size (q:=binary q) (δ:=0) (binary_pos hq) (binary_total q) hn
    (show 0 < η/16 by positivity) (fun _ => by simp) _ he
  · norm_num
    exact hN
  intro a ha
  exact hs a (by simpa only [add_zero,binary,if_true] using ha true)

/-- Uniform even with a bounded bias of η/32 in the physical yes probability. -/
theorem false_negative (hq : q ∈ Icc (0:ℝ) 1) (hη : 0 < η)
    (hz : η/4 - η/64 ≤ |z-1/2|) (hb : |q-z| ≤ η/32)
    (he : 0 < e) (hn : 0 < N) (hN : Real.log (4/e) ≤ 2*(N:ℝ)*(η/16)^2) :
    risk (binary q) (fun a : Record Bool N => ¬ detects η a) ≤ e := by
  refine tails hq hη he hn hN ?_
  intro a ha hmiss
  apply hmiss
  rw [abs_sub_comm q] at hb
  rw [abs_sub_comm] at ha
  unfold detects
  linarith only [hη,hz,hb,ha,abs_sub_le z q (1/2),abs_sub_le q (empirical a true) (1/2)]

theorem false_positive (hq : q ∈ Icc (0:ℝ) 1) (hη : 0 < η)
    (hz : |z-1/2| ≤ η/64) (hb : |q-z| ≤ η/32)
    (he : 0 < e) (hn : 0 < N) (hN : Real.log (4/e) ≤ 2*(N:ℝ)*(η/16)^2) :
    risk (binary q) (fun a : Record Bool N => detects η a) ≤ e := by
  refine tails hq hη he hn hN ?_
  intro a ha hdet
  unfold detects at hdet
  linarith only [hη,hz,hb,ha,hdet,abs_sub_le (empirical a true) q (1/2),abs_sub_le q z (1/2)]

theorem binary_lower (hq : q ∈ Icc (0:ℝ) 1)
    (hz : |z-1/2| ≤ 1/4) (hb : |q-z| ≤ η)
    (he : 0 < e) (hf : e ≤ 1/4)
    (D : Record Bool N → ℝ) (hD : ∀ a, D a ∈ Icc (0:ℝ) 1)
    (hP : 1-e ≤ acceptance q D) (hQ : acceptance z D ≤ e) :
    Real.log (1/e) ≤ 16*(N:ℝ)*η^2 := by
  have hm (i : Bool) : 1/4 ≤ binary z i := by
    rw [abs_le] at hz
    cases i <;> simp only [binary,if_true,Bool.false_eq_true,if_false] <;> linarith
  have hc (i : Bool) : |binary q i - binary z i| ≤ η := by
    cases i
    · change |1-q-(1-z)| ≤ η
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact hb
    · exact hb
  have h := testing (binary_pos hq) (binary_total q) (binary_total z)
    (by norm_num : (0:ℝ) < 1/4) hm hc hD he (by linarith only [hf]) hP hQ
  norm_num at h
  linarith only [h,confidence_factor he hf]

#print axioms binary_total
#print axioms binary_pos
#print axioms false_negative
#print axioms false_positive
#print axioms binary_lower
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Counter
