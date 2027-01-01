import TorusDefectBound

/-! # High-frequency charge almost commutes with the exact interacting evolution -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Short (Section retain)
open AntiWick.Infinite.Packet.Charge (ball)
variable {R L : ℝ} {S : Finset Site}

def evolution (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a) :
    Section → Path ↥neutral
  | none => continuum b ρ ha
  | some J => cylinder b ρ ha J

theorem local_change (ha : Window u a) (hL : WeakBound u a L)
    (hR : 0 < R) (hS : ball R ⊆ S)
    (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Section)
    (j : I) (θ r : ℝ) (x : ↥neutral) :
    let V := rotation (omitted S j) θ
    let H := (evolution b ρ ha J).H r
    ‖V (H x) - H (V x)‖ ≤ L * (2*a*(|θ|/R^3)) * ‖x‖ := by
  have ht := time_mem ha.pos s r
  have h (F : Section) (z : Labels) :
      let g := fun w => u.H (retain F (data b ρ ha.pos b.unit (time s a r) w))
      |g (turn (omitted S j) θ z) - g z| ≤ L * (2*a*(|θ|/R^3)) :=
    (hL.2 _ (data_mem b ρ ha.pos ht _ z)
      _ (data_mem b ρ ha.pos ht _ (turn (omitted S j) θ z)) F).trans
        (mul_le_mul_of_nonneg_left (displacement hR hS b ρ ha.pos _ j θ z) hL.1)
  cases J with
  | none =>
    exact commutator _ _ _ (symbol_measurable b ρ ha ht b.unit)
      (global_bound b ρ ha ht b.unit) (invariant b ρ ha ht) (h none) x
  | some F =>
    exact commutator _ _ _ (section_measurable b ρ ha ht F b.unit)
      (section_bound b ρ ha ht F b.unit) (section_invariant b ρ ha ht F) (h (some F)) x

def probe (S : Finset Site) (j : I) (θ h : ℝ) :=
  (rotation (omitted S j) (θ*h)).toContinuousLinearMap

theorem evolution_bound (ha : Window u a) (hL : WeakBound u a L)
    (hR : 0 < R) (hS : ball R ⊆ S)
    (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Section)
    (j : I) (κ θ r t : ℝ) {h : ℝ} (hh : 0 < h) :
    let U := (evolution b ρ ha J).U (κ/h) r t
    ‖probe S j θ h * U - U * probe S j θ h‖ ≤
      (2*a*L * |κ| * |θ| * |t-r|)/R^3 := by
  have hl := hL.1
  have hp := ha.pos
  refine (move (evolution b ρ ha J) (probe S j θ h) (κ/h) r t
    (K:=L*(2*a*(|θ*h|/R^3))) (by positivity)
    (local_change ha hL hR hS b ρ J j (θ*h))).trans_eq ?_
  rw [abs_div,abs_mul θ h,abs_of_pos hh]
  field_simp

#print axioms local_change
#print axioms evolution_bound

end ADM.Quantum.TorusAtlas.Clip.Defect
