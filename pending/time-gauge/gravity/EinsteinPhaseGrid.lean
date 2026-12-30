import EinsteinPhaseLattice
import EinsteinPhasePair

/-! # Full-dimensional shells passing the endpoint phase test -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Flow.DeSitter Flow.DeSitter.Torus
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 850000

private theorem phase_total (g : Triad) :
    (frequencies g).sum = Phase.total g.a.1.val g.b.1.val := by
  rw [Phase.total,g.sum]
  rfl

/-- A single phase threshold and dilation give n⁶ distinct supports at
every scale Dn. Selection of the polarization comes after the phase test. -/
theorem phase_grid (c s t : ℝ) (he : eta c s ≠ eta c t) (A B : ℂ)
    (hne : A ≠ 0 ∨ B ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      ∃ f : Grid n → Triad, Function.Injective (fun z => (f z).support) ∧
        ∀ z, Good ((D:ℝ)*n) (f z) ∧
          δ ≤ ‖A * Window.oscillation c (frequencies (f z)).sum t -
            B * Window.oscillation c (frequencies (f z)).sum s‖ := by
  obtain ⟨D,hD,hπ,box⟩ := Phase.boxes (4 * max |eta c s| |eta c t| / Real.pi)
  rw [div_lt_iff₀ Real.pi_pos,mul_comm (D:ℝ)] at hπ
  obtain ⟨δ,hδ,pair⟩ := phase_pair c s t he A B hne (Nat.cast_pos.mpr hD) hπ
  refine ⟨δ,hδ,D,hD,fun n hn => ?_⟩
  let amp (S : ℝ) := ‖A * Window.oscillation c S t - B * Window.oscillation c S s‖
  have index (z : Grid n) :
      ∃ j : Fin 2, δ ≤ amp (Phase.total (Phase.left D z j) (Phase.right D z)) := by
    rcases pair _ _ (Phase.paired_step hD hn z (box n hn z)) with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  choose i hi using index
  have site (z : Grid n) : ∃ g : Triad, g.a.1.val = Phase.left D z (i z) ∧
      g.b.1.val = Phase.right D z ∧ Good ((D:ℝ)*n) g := by
    obtain ⟨ha,hb,hd⟩ := Phase.forward hD hn z (i z)
    exact select (by positivity) ha hb hd (box n hn z (i z))
  choose f ha hb good using site
  refine ⟨f,?_,fun z => ⟨good z,?_⟩⟩
  · intro x y h
    obtain ⟨a,b⟩ := Good.recover (good x) (good y) h
    apply Phase.recover (D := D) (i := i x) (j := i y)
    · rw [← ha,← ha,a]
    · rw [← hb,← hb,b]
  · rw [phase_total,ha,hb]
    exact hi z

#print axioms phase_grid

end ADM.Quantum.HJ.TensorCubic.Shell
