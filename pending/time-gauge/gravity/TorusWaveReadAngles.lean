import TorusInsideWave
import TorusShort
import TorusCappedPacket

/-! # How a translation flips two signs of the 3–4–5 wave -/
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

open EinsteinVertex (k₁ k₂)

theorem axes (t : Triad i j k) :
    (∃ m : I, i.1.val m ≠ 0 ∧ j.1.val m = 0) ∧
    (∃ m : I, j.1.val m ≠ 0 ∧ i.1.val m = 0) := by
  rcases t.incoming with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rw [hi,hj]
  · exact ⟨⟨0,by norm_num [k₁],by norm_num [k₂]⟩,⟨1,by norm_num [k₂],by norm_num [k₁]⟩⟩
  · exact ⟨⟨1,by norm_num [k₂],by norm_num [k₁]⟩,⟨0,by norm_num [k₁],by norm_num [k₂]⟩⟩

def Rotation (m : I) (v : ℝ) (l : Site) (x : ℝ) :=
  ∀ e : Bool, Bargmann.phase (AntiWick.Infinite.component m) v (.inr (l,e)) = (x:ℂ)

theorem minus {m : I} {v : ℝ} (h : v * (i.1.val m:ℝ) = Real.pi) :
    Rotation m v i (-1) := by
  intro e
  cases e <;> simp [Bargmann.phase,AntiWick.Infinite.component,h,Complex.exp_neg,Complex.exp_pi_mul_I]

theorem plus_one {m : I} {v : ℝ} (h : i.1.val m = 0) : Rotation m v i 1 := by
  intro e
  simp [Bargmann.phase,AntiWick.Infinite.component,h]

theorem first_turn (t : Triad i j k) :
    ∃ (m : I) (v : ℝ), Rotation m v i (-1) ∧ Rotation m v j 1 ∧ Rotation m v k (-1) := by
  obtain ⟨m,hx,hy⟩ := (axes t).1
  have hp := div_mul_cancel₀ Real.pi (show (i.1.val m:ℝ) ≠ 0 by exact_mod_cast hx)
  refine ⟨m,_,minus hp,plus_one hy,minus ?_⟩
  rwa [← t.closed,Pi.add_apply,hy,add_zero]

theorem second_turn (t : Triad i j k) :
    ∃ (m : I) (v : ℝ), Rotation m v i 1 ∧ Rotation m v j (-1) ∧ Rotation m v k (-1) := by
  obtain ⟨m,hx,hy⟩ := (axes t).2
  have hp := div_mul_cancel₀ Real.pi (show (j.1.val m:ℝ) ≠ 0 by exact_mod_cast hx)
  refine ⟨m,_,plus_one hy,minus hp,minus ?_⟩
  rwa [← t.closed,Pi.add_apply,hy,zero_add]

#print axioms first_turn
#print axioms second_turn

end ADM.Quantum.TorusAtlas.Clip.WaveRead
