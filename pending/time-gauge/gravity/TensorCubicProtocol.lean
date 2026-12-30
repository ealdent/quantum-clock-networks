import TensorCubicDecoder

/-! # A single protocol using only rate-conditioned controls, for either sign of expansion -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Readout
open Binary
open scoped ComplexConjugate

namespace Scale
variable {d u v : ℝ} {p : ℝ → ℂ}

def standard (R : ℝ) : ℝ := if 0 < R then -4 else 4

theorem standard_ne (R : ℝ) : standard R ≠ 0 := by unfold standard; split <;> norm_num

theorem standard_rate (c r : ℝ) :
    standard (DeSitter.rate c r) = standard (hubble c) := by
  simp only [standard,DeSitter.rate,mul_pos_iff_of_pos_right (size_pos c r)]

theorem standard_positive (hc : c ≠ 0) : 0 < c / standard (hubble c) := by
  unfold standard hubble
  split <;> rcases lt_or_gt_of_ne hc with h|h <;> linarith

structure Protocol (g : Triad) where
  choice : ℝ → ℕ
  large : ∀ d, d ≠ 0 → 2 ≤ choice d
  detects : ∀ d, d ≠ 0 → calibration d (choice d) g ≠ 0

theorem design (e : Catalog) (g : Triad) (h : V g ≠ 0) : Nonempty (Protocol g) := by
  have a (d : ℝ) : ∃ n : ℕ, d ≠ 0 → 2 ≤ n ∧ calibration d n g ≠ 0 := by
    by_cases hd : d = 0
    · exact ⟨2,fun b => (b hd).elim⟩
    obtain ⟨n,hn,hg⟩ := reference e hd g h
    exact ⟨n,fun _ => ⟨hn,hg⟩⟩
  choose n hn using a
  exact ⟨⟨n,fun d hd => (hn d hd).1,fun d hd => (hn d hd).2⟩⟩

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

def controlAt (R : ℝ) := control (standard R) (P.choice (standard R)) R

def applied (c r : ℝ) := P.controlAt (Torus.probeRate e (Torus.state e c r) 0)

theorem signal (c : ℝ) :
    P.applied e c = schedule (standard (hubble c)) (P.choice (standard (hubble c))) c := by
  funext r
  rw [applied,Torus.signed_rate,controlAt,standard_rate,schedule]

def report (Y : ℝ → fixed e) : ℝ × ℝ :=
  let d := standard (Torus.probeRate e (Y 0) 0)
  (estimate e d (P.choice d) g Y, properTime e d (P.choice d) g Y)

theorem realizes (hc : c ≠ 0) :
    ∃ s t, History s t (P.applied e c) ∧
      Trials e s t c (P.applied e c) (model e s t c (P.applied e c)) := by
  rw [P.signal]
  have h := (dial (standard_ne _) (standard_positive hc)).runs (standard_ne _)
    (P.large _ (standard_ne (hubble c)))
  exact ⟨_,_,h,model_trials e h.toBump hc⟩

theorem reads (hc : c ≠ 0) (h : History s t (P.applied e c)) {Y : ℝ → fixed e}
    (hy : Trials e s t c (P.applied e c) Y) : P.report e Y = (c,t) := by
  rw [P.signal] at h hy
  have q := decode e (standard_ne _) (standard_positive hc) g
    (P.large _ (standard_ne (hubble c))) (P.detects _ (standard_ne _)) h hy
  simp only [report,hy.start,Torus.signed_rate,standard_rate,q.1,q.2]

end Protocol

theorem fixed_triangle (e : Catalog) :
    ∃ P : Protocol (family 0), ∀ c : ℝ, c ≠ 0 →
      (∃ s t, History s t (P.applied e c) ∧
        Trials e s t c (P.applied e c) (model e s t c (P.applied e c))) ∧
      ∀ s t, History s t (P.applied e c) → ∀ Y : ℝ → fixed e,
        Trials e s t c (P.applied e c) Y → P.report e Y = (c,t) := by
  obtain ⟨P⟩ := design e (family 0) fundamental
  exact ⟨P,fun _ hc => ⟨P.realizes e hc,fun _ _ h _ hy => P.reads e hc h hy⟩⟩

#print axioms fixed_triangle
#print axioms Protocol.realizes
#print axioms Protocol.reads

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
