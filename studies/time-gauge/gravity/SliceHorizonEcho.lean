import SliceHorizonConfined

/-! # Almost saturating the constrained bound while restoring the field -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
open Word

/-- Enter the corner (-r,-1), traverse the sides of a centered
    rectangle m times, and leave each time by returning to this corner. -/
def laps (r : ℝ) : ℕ → Word
  | 0 => Word.b (-1) (a (-r) nil)
  | m+1 =>
    a (-r) <| a (-r) <| Word.b (-1) <| Word.b (-1) <| a r <| a r <| Word.b 1 <| Word.b 1 (laps r m)

def echo (m : ℕ) (r : ℝ) := a r (Word.b 1 (laps r m))

theorem lap_path {r : ℝ} (hr : |r| ≤ 1) (m : ℕ) :
    (laps r m).x = -r ∧ (laps r m).y = -1 ∧ (laps r m).length = 8*m+2 ∧
    (laps r m).area = 4*m*r ∧ (laps r m).Bounded ∧ (laps r m).confined 1 := by
  induction m with
  | zero => simp [laps,x,y,length,area,Word.Bounded,confined,hr]
  | succ m ih =>
    rcases ih with ⟨hx,hy,hl,ha,hb,hc⟩
    simp only [laps,x,y,length,area,Word.Bounded,confined,hx,hy,hl,ha,hb,hc]
    simp [hr]
    all_goals try constructor
    all_goals first | omega | exact hr | trivial | ring

theorem echo_path {r : ℝ} (hr : |r| ≤ 1) (m : ℕ) :
    (echo m r).x = 0 ∧ (echo m r).y = 0 ∧ (echo m r).length = 8*m+4 ∧
    (echo m r).area = 4*m*r ∧ (echo m r).Bounded ∧ (echo m r).confined 1 := by
  obtain ⟨hx,hy,hl,ha,hb,hc⟩ := lap_path hr m
  simp [echo,x,y,length,area,Word.Bounded,confined,hx,hy,hl,ha,hb,hc,hr]
#print axioms lap_path
#print axioms echo_path

end ADM.Slice.GraphFlux.ProperNormal.Horizon
