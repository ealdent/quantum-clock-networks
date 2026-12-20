import Formal.ClockWindowCertPhysical

/-!
A single attained minimum in scaled units applies to every nonzero
coupling. Both endpoints are actual readings of an optimal rule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

open Spectrum

theorem initial : (2498098455880/10^9:ℝ) ∈ possible 1 := by
  obtain ⟨J,k,R,_,_,_,w⟩ := window (a:=1) one_ne_zero
  refine ⟨J,k,R,0,2498098455880/10^9,by norm_num,fun i => ?_⟩
  simpa using w i

theorem least : ∃ T, 7886606865/10000000 < T ∧ T ≤ 2498098455880/10^9 ∧
    ∀ a : ℝ, a ≠ 0 → IsLeast (possible a) T := by
  have g := (criterion one_ne_zero).mp initial
  obtain ⟨r,⟨b,f⟩,s⟩ := attainment (by exact div_nonneg g.1 (by norm_num)) g.2
  have j (a : ℝ) (h : a ≠ 0) : IsLeast (possible a) (2*r) := by
    refine ⟨(criterion h).mpr ⟨by positivity,by rwa [show 2*r/2=r by ring]⟩,?_⟩
    intro t w
    have l := (criterion h).mp w
    have d := s (show t/2 ∈ _ from ⟨div_nonneg l.1 (by norm_num),l.2⟩)
    linarith
  refine ⟨2*r,?_,(j 1 one_ne_zero).2 initial,j⟩
  obtain ⟨J,k,R,L,H,v,u⟩ := (j 1 one_ne_zero).1
  exact (span_clock R one_ne_zero L H u).trans_eq v

theorem endpoints {T : ℝ} (m : IsLeast (possible a) T) (h : a ≠ 0)
    (R : Rule levels a A) (b : |a| * (H-L) = T) (w : ∀ i, R.time i ∈ Set.Icc L H) :
    (∃ i, R.time i = L) ∧ ∃ j, R.time j = H := by
  haveI := inhabited R
  obtain ⟨i,_,e⟩ := exists_min_image univ R.time univ_nonempty
  obtain ⟨j,_,f⟩ := exists_max_image univ R.time univ_nonempty
  have d := m.2 (show |a| * (R.time j - R.time i) ∈ possible a from
    ⟨A,_,R,_,_,rfl,fun x => ⟨e x (mem_univ x),f x (mem_univ x)⟩⟩)
  rw [← b] at d
  have q := le_of_mul_le_mul_left d (abs_pos.mpr h)
  exact ⟨⟨i,by linarith [(w i).1,(w j).2]⟩,⟨j,by linarith [(w i).1,(w j).2]⟩⟩

end ClockNetwork.WindowCert
