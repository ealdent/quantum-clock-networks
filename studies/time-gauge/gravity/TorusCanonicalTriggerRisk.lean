import TorusCanonicalTriggerMonitor
/-! # Concentration of the first crossing, including the probability of timeout -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

/-- The last grid point is reserved for a mandatory timeout intervention.
The trigger has to beat this endpoint, not merely lie close to the target. -/
def fault {α : Type} (r : Reading a) (e : ℝ) (k : ℕ) (g : ℕ → Reading a)
    (z : Trail α k) : ℝ :=
  if mark z < k ∧ |(g (mark z)).val - r.val| ≤ 2*e then 0 else 1

theorem fault_unit {α : Type} (r : Reading a) (e : ℝ) (k : ℕ) (g : ℕ → Reading a)
    (z : Trail α k) : 0 ≤ fault r e k g z ∧ fault r e k g z ≤ 1 := by
  unfold fault
  split <;> norm_num

theorem weighted_step (R : Protocol P L Y) (h : ℝ) (r : Reading a) (k : ℕ)
    (g : ℕ → Reading a) (f : Logs R h (k+1) → ℝ) :
    ∑ z, mass R h r (k+1) g z * f z =
      ∑ i, R.law h (g 0) i * (if r.val ≤ L.display i then f (i,none)
        else ∑ z, mass R h r k (tail g) z * f (i,some z)) := by
  rw [sum_step]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : r.val ≤ L.display i
  · simp [mass,amplitude,hi,amp_sq]
  simp only [mass,amplitude,if_neg hi,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_mul,zero_add,norm_mul,mul_pow,amp_sq,mul_assoc,Finset.mul_sum]

def risk (R : Protocol P L Y) (h : ℝ) (e : ℝ) := 1 / ((R.steps h:ℝ) * L.margin e ^ 2)

theorem risk_nonneg (R : Protocol P L Y) (h : ℝ) (e : ℝ) : 0 ≤ risk R h e := by
  unfold risk
  positivity

theorem track_crossing (R : Protocol P L Y) (h : ℝ) (hn : 0 < R.steps h)
    (r : Reading a) {e : ℝ} (he : 0 < e) (k : ℕ) (g : ℕ → Reading a)
    (h₀ : (g 0).val ≤ r.val + 2*e) (he₁ : r.val + 2*e < (g k).val)
    (hg : ∀ i, i < k → (g (i+1)).val ≤ (g i).val + e) :
    ∑ z, mass R h r k g z * fault r e k g z ≤ (k:ℝ) * risk R h e := by
  classical
  have hn₀ := risk_nonneg R h e
  induction k generalizing g with
  | zero => exact False.elim (he₁.not_ge h₀)
  | succ k ih =>
    let B (i : R.Tape h) := if L.bad e (g 0) i then R.law h (g 0) i else 0
    have hb : ∑ i, B i ≤ risk R h e := by
      have hq := L.ideal_risk he (g 0) hn
      rw [Trials.risk,Trials.mass,Finset.sum_filter] at hq
      exact hq
    have hb₀ (i : R.Tape h) : 0 ≤ B i := by
      unfold B
      split
      · exact R.law_nonneg ..
      · exact le_rfl
    have hnxt (i : R.Tape h) (z : Logs R h k) :
        fault r e (k+1) g (i,some z) = fault r e k (tail g) z := by
      simp [fault,mark,tail]
    rw [weighted_step]
    calc
      _ ≤ ∑ i, (B i + R.law h (g 0) i * ((k:ℝ) * risk R h e)) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := R.law_nonneg h (g 0) i
        by_cases hu : L.bad e (g 0) i
        · refine le_add_of_le_of_nonneg ?_ (by positivity)
          rw [show B i = R.law h (g 0) i from if_pos hu]
          apply mul_le_of_le_one_right hi
          split
          · exact (fault_unit ..).2
          refine le_trans ?_ (mass_one R h r k (tail g)).le
          exact Finset.sum_le_sum fun z _ =>
            mul_le_of_le_one_right (mass_pos ..) (fault_unit ..).2
        have ha : |(g 0).val - L.display i| < e := lt_of_not_ge hu
        have hp := abs_lt.mp ha
        apply le_add_of_nonneg_of_le (hb₀ i)
        apply mul_le_mul_of_nonneg_left _ hi
        split
        next hv =>
          have hd : |(g 0).val - r.val| ≤ 2*e :=
            abs_le.mpr ⟨by linarith,by linarith⟩
          rw [fault,if_pos ⟨Nat.zero_lt_succ _,hd⟩]
          positivity
        next hv =>
          simp_rw [hnxt]
          refine ih (tail g) ?_ he₁ (fun j hj => hg (j+1) (Nat.succ_lt_succ hj))
          change (g 1).val ≤ _
          linarith [hg 0 (Nat.zero_lt_succ k), lt_of_not_ge hv]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,R.law_total,one_mul,Nat.cast_succ]
        linarith

#print axioms fault_unit
#print axioms weighted_step
#print axioms risk_nonneg
#print axioms track_crossing

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
