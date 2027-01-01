import TorusCanonicalTriggerJoint
import TorusCanonicalTriggerRisk
/-! # Ordered monitoring windows and risk of a failed or mistimed trigger -/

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
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

open scoped Classical

/-- Admissibility of the *actual* grid. A controller needs only the
threshold and a limit of k tests. The final time has a safety margin. -/
structure Sweep (r : Reading a) (e : ℝ) (k : ℕ) (g : ℕ → Reading a) : Prop where
  start : (g 0).val ≤ r.val
  finish : r.val + 2*e < (g k).val
  ordered : ∀ i j : ℕ, i ≤ j → j ≤ k → (g i).val ≤ (g j).val
  step : ∀ i, i < k → (g (i+1)).val ≤ (g i).val + e


/-- The second grid may use the first observed stop number. Its bracket
is needed only when the first alarm was genuinely activated on time. -/
structure Windows (r t : Reading a) (e : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) : Prop where
  first : Sweep r e k g
  hand : ∀ i, i ≤ k → (g i).val ≤ (f i 0).val
  ordered : ∀ i, i ≤ k → ∀ j l : ℕ, j ≤ l → l ≤ k → (f i j).val ≤ (f i l).val
  final : ∀ i, i ≤ k → (f i k).val ≤ (f k k).val
  second : ∀ i, i < k → |(g i).val - r.val| ≤ 2*e → Sweep t e k (f i)

variable {e : ℝ}

/-- All moves in the run use forward evolution, even on low-probability paths. -/
theorem Windows.forward (hw : Windows r t e k g f) (o : Reports R h k) :
    let i := mark o.1.1
    let j := mark o.2.1
    (∀ l : ℕ, l < k → (g l).val ≤ (g (l+1)).val ∧ (f i l).val ≤ (f i (l+1)).val) ∧
    (g i).val ≤ (f i 0).val ∧ (f i 0).val ≤ (f i j).val ∧ (f i j).val ≤ (f k k).val :=
  ⟨fun l hl => ⟨hw.first.ordered l (l+1) (Nat.le_succ l) hl,
    hw.ordered _ (mark_le _) l (l+1) (Nat.le_succ l) hl⟩,
    hw.hand _ (mark_le _),
    hw.ordered _ (mark_le _) 0 _ (Nat.zero_le _) (mark_le _),
    (hw.ordered _ (mark_le _) _ _ (mark_le _) le_rfl).trans (hw.final _ (mark_le _))⟩

def Timely {α : Type} (r : Reading a) (e : ℝ) (k : ℕ) (g : ℕ → Reading a)
    (z : Trail α k) : Prop := mark z < k ∧ |(g (mark z)).val - r.val| ≤ 2*e

def missed {α : Type} (r t : Reading a) (e : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (z u' : Trail α k) : ℝ :=
  if Timely r e k g z ∧ Timely t e k (f (mark z)) u' then 0 else 1

theorem missed_ideal (R : Protocol P L Y) (h : ℝ) (hn : 0 < R.steps h)
    (hw : Windows r t e k g f) (he : 0 < e) :
    ∑ z, ∑ u', mass R h r k g z * mass R h t k (f (mark z)) u' * missed r t e k g f z u' ≤
      2*k*risk R h e := by
  have h₁ := track_crossing R h hn r he k g
    (hw.first.start.trans (le_add_of_nonneg_right (by positivity))) hw.first.finish hw.first.step
  have hc (z : Logs R h k) :
      ∑ u', mass R h t k (f (mark z)) u' * missed r t e k g f z u' ≤
      fault r e k g z + k * risk R h e := by
    by_cases hz : Timely r e k g z
    · have hb := hw.second _ hz.1 hz.2
      have ht := track_crossing R h hn t he k (f (mark z))
        (hb.start.trans (le_add_of_nonneg_right (by positivity))) hb.finish hb.step
      have hq (u' : Logs R h k) : missed r t e k g f z u' =
          fault t e k (f (mark z)) u' := by
        simp only [missed,hz,true_and]
        by_cases hu : Timely t e k (f (mark z)) u'
        · exact (if_pos hu).trans (if_pos hu).symm
        · exact (if_neg hu).trans (if_neg hu).symm
      simp_rw [hq]
      exact ht.trans (le_add_of_nonneg_left (fault_unit ..).1)
    · have hf : fault r e k g z = 1 := if_neg hz
      simp only [missed,hz,false_and,if_false,mul_one,mass_one,hf]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (risk_nonneg ..))
  calc
    _ ≤ ∑ z, mass R h r k g z * (fault r e k g z + k * risk R h e) := by
      apply Finset.sum_le_sum
      intro z _
      simp only [mul_assoc,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hc z) (mass_pos ..)
    _ ≤ _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass_one,one_mul]
      linarith only [h₁]

#print axioms Windows.forward
#print axioms missed_ideal

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
