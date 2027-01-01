import TorusWaveReadFlip

/-! # The two translation classes and the third mixed difference -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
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

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

abbrev high : Corner := (true,true,true)
abbrev low : Corner := (true,true,false)

def SymmetricCorners (f : Corner → ℝ) : Prop :=
  (∀ x y z : Bool, f (!x,y,!z) = f (x,y,z)) ∧
  (∀ x y z : Bool, f (x,!y,!z) = f (x,y,z))

def Pairwise (f : Corner → ℝ) : Prop :=
  ∃ g l n : Bool → Bool → ℝ, ∀ x y z, f (x,y,z) = g x y + l x z + n y z

theorem pairwise_zero {f : Corner → ℝ} (h : Pairwise f) : alternating f = 0 := by
  obtain ⟨g,l,n,e⟩ := h
  simp only [alternating,Fintype.sum_prod_type,Fintype.sum_bool,polarity,e]
  ring

theorem reduced {f : Corner → ℝ} (h : SymmetricCorners f) :
    alternating f = 4 * (f high - f low) := by
  have a (y z : Bool) : f (false,y,z) = f (true,y,!z) := by simpa using h.1 true y (!z)
  have q (z : Bool) : f (true,false,z) = f (true,true,!z) := by simpa using h.2 true true (!z)
  simp only [alternating,Fintype.sum_prod_type,Fintype.sum_bool,polarity,a,q,high,low,
    Bool.not_true,Bool.not_false]
  ring

theorem polarity_not (z : Bool) : polarity (!z) = -polarity z := by
  cases z <;> simp [polarity]

theorem labels_symmetric (t : Triad i j k) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (d : ℝ) {f : Labels → ℝ} (hf : ∀ m, Invariant (AntiWick.Infinite.component m) f) :
    SymmetricCorners (fun w => f (cornerLabel b ρ i j k d w)) := by
  constructor
  · intro x y z
    obtain ⟨m,v,hi,hj,hk⟩ := first_turn t
    have ht := hf m v (InsideWave.label b ρ i j k d (polarity x) (polarity y) (polarity z))
    rw [turn_label t b ρ _ _ _ _ hi hj hk] at ht
    simpa only [cornerLabel,corner,InsideWave.label,polarity_not,neg_one_mul,one_mul] using ht
  · intro x y z
    obtain ⟨m,v,hi,hj,hk⟩ := second_turn t
    have ht := hf m v (InsideWave.label b ρ i j k d (polarity x) (polarity y) (polarity z))
    rw [turn_label t b ρ _ _ _ _ hi hj hk] at ht
    simpa only [cornerLabel,corner,InsideWave.label,polarity_not,neg_one_mul,one_mul] using ht

#print axioms pairwise_zero
#print axioms reduced
#print axioms labels_symmetric

end ADM.Quantum.TorusAtlas.Clip.WaveRead
