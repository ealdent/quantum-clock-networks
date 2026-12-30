import TorusWaveRead

/-! # The parity of the total number in the two senses of one polarized site -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick (turn character)

def mark (k : Site) : AllMode → ℝ :=
  Sum.elim (fun _ => 0) fun l => if l.1 = k then 1 else 0

def occupied (k : Site) (μ : AllOcc) : ℕ :=
  μ.count (.inr (k,true)) + μ.count (.inr (k,false))

def sign (k : Site) (μ : AllOcc) := (-1 : ℂ) ^ occupied k μ

def flip (k : Site) := turn (mark k) Real.pi

theorem mark_sum (k : Site) (μ : AllOcc) :
    (μ.map (mark k)).sum = (occupied k μ:ℝ) := by
  induction μ using Multiset.induction_on with
  | empty => simp [occupied]
  | cons m μ ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    rcases m with g|⟨l,e⟩
    · simp [mark,occupied]
    cases e <;> by_cases h : l = k <;>
      simp [mark,occupied,h,Ne.symm] <;> ring

theorem sign_eq (k : Site) (μ : AllOcc) :
    character (mark k) Real.pi μ = sign k μ := by
  rw [character,mark_sum,sign,← Complex.exp_pi_mul_I,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sign_unit (k : Site) (μ : AllOcc) : ‖sign k μ‖ = 1 := by simp [sign]

theorem sign_cancel (k : Site) (μ : AllOcc) : sign k μ * sign k μ = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem flip_phase (k l : Site) (e : Bool) :
    Bargmann.phase (mark k) Real.pi (.inr (l,e)) = if l = k then (-1:ℂ) else 1 := by
  by_cases h : l = k <;> simp [Bargmann.phase,mark,h,Complex.exp_pi_mul_I]

theorem flip_twice (k : Site) (x : Labels) : flip k (flip k x) = x := by
  funext m
  rcases m with g|⟨l,e⟩
  · simp [flip,turn,Bargmann.phase,mark]
  simp only [flip,turn,flip_phase]
  split <;> simp

#print axioms mark_sum
#print axioms sign_eq
#print axioms flip_twice

end ADM.Quantum.TorusAtlas.Clip.WaveParity
