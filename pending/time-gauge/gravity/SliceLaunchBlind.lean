import SliceLaunchDetector
import SliceLaunchSlots

/-! # An exact false positive on the common initial vacuum slice -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (vacuum vacuum_unit)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Branch (meter hermitian contraction strict)
variable {s c a h δ : ℝ} {u : Atlas s c} {n : ℕ} {F : Fin (n+1) → Frame}
  {i₀ : Fin (n+1)} {K : Quantum.AntiWick.Infinite.End}

/-- Five genuinely different marked launches, with a common nonzero amplitude
arbitrarily close to zero. The same physical shear meter is used in both tests.
The calibration endpoints are p and 0 in slot zero. -/
theorem blind (w : Window u a) (hδ : 0 < δ) :
    ∃ (p : ℝ) (q : Fin 5 → Entry u a), 0 < |p| ∧ |p| < δ ∧
      (∀ j, (q j).j = j ∧ (q j).p = p) ∧
      ∀ (b : Gauge u) (ρ : TorusQuantum.Width) (h : ℝ), h ≠ 0 →
      ∀ i₀ : Fin 5, let P := Sample.measurement (meter a ρ 0 p 0 h) 4
      (∀ k, Initial q b i₀ P h k) ∧
      (∃ k, ¬ Pulse (frames q b) i₀ P h k) ∧ ¬ Exact (frames q b) i₀ P h := by
  obtain ⟨p,q,hp,hδ',hslot⟩ := slots w hδ
  refine ⟨p,q,hp,hδ',hslot,?_⟩
  intro b ρ h hh i₀ P
  have ha := hermitian a ρ 0 p 0 h
  have hc := contraction a ρ 0 p 0 h
  have hs := strict ρ a 0 p 0 h
  have hm := Sample.povm ha hc 4
  have hd : (q 0).j ≠ (q 1).j := by rw [(hslot 0).1,(hslot 1).1]; decide
  have hf := fails (q:=q) hh ha hc hs b i₀ (i:=0) (j:=1) (Or.inl hd)
  refine ⟨fun _ => initial_of_blocks hm.total ?_,hf,fun he => ?_⟩
  · intro i j hn
    exact False.elim (hn (by rw [(hslot i).2,(hslot j).2]))
  · obtain ⟨k,hk⟩ := hf
    exact hk (he.pulse k)
#print axioms blind

end Ensemble

end ADM.Slice
