import TorusCounterflowAverage

/-! # Canonical data of either low-frequency direction -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open TorusAtlas.Clip (qr encode)
open LatticeAtlas (coefficient)
open SymbolTest (coefficient_at)
variable (B : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem q_wave (r : ℝ) (i : Site) (k : Fin 2) :
    qr (Chart.unitFrame B) ((r / B.width (axis 0)) • TorusAtlas.wave (axis 0) 0) i k =
    if i = axis 0 ∧ k = 0 then r else 0 := by
  have he : LatticeAtlas.envelope (idx i 0) = LatticeAtlas.envelope (idx i k) := by
    fin_cases k
    · rfl
    exact (Cost.envelope_pair _).symm
  have hg := coefficient_at (r / B.width (axis 0)) (axis 0) i 0 k
  unfold coefficient at hg
  simp only [qr,Chart.unitFrame,div_one,he,mul_right_comm _ (B.width i)]
  erw [hg]
  split
  · rename_i h
    rw [h.1,div_mul_cancel₀ _ (B.pos _).ne']
  rw [zero_mul]

theorem p_wave (r : ℝ) (i : Site) (k : Fin 2) :
    TorusAtlas.Clip.pi (Chart.unitFrame B) ((r * B.width (axis 0)) • TorusAtlas.wave (axis 0) 1) i k =
    if i = axis 0 ∧ k = 1 then r else 0 := by
  have he : LatticeAtlas.envelope (idx i 0) = LatticeAtlas.envelope (idx i k) := by
    fin_cases k
    · rfl
    exact (Cost.envelope_pair _).symm
  have hg := coefficient_at (r * B.width (axis 0)) (axis 0) i 1 k
  unfold coefficient at hg
  simp only [TorusAtlas.Clip.pi,Chart.unitFrame,one_mul,he]
  erw [hg]
  split
  · rename_i h
    rw [h.1,mul_div_cancel_right₀ _ (B.pos _).ne']
  rw [zero_div]

def position (r : ℝ) := (r / B.width (axis 0)) • TorusAtlas.wave (axis 0) 0
def impulse (r : ℝ) (b : Bool) := ((if b then -r else r) * B.width (axis 0)) •
  TorusAtlas.wave (axis 0) 1

theorem encode_target (r : ℝ) (b : Bool) :
    canonical B ρ (position B r) (impulse B r b) = target r b := by
  rw [Chart.canonical_eq]
  funext m
  rcases m with g|⟨i,d⟩
  · cases b <;> apply Complex.ext <;> simp [position,impulse,encode,target,low,TorusAtlas.wave]
  cases b <;> cases d <;> by_cases hi : i = axis 0 <;>
    apply Complex.ext <;> simp only [encode,position,impulse,q_wave,p_wave] <;>
      simp [target,low,hi]

#print axioms q_wave
#print axioms p_wave
#print axioms encode_target

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
