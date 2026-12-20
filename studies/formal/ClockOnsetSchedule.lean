import Formal.ClockOnsetSpacing
import Formal.ClockOnsetArbitrary

/-!
A complete clock readout containing both the earlier determining grid and any designated target. It is chosen independently of preparations and record tests.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
variable {Λ : Finset ℝ} {h : ℝ} {p : ℝ → ℝ}

open FiniteDial Spectrum
variable {A : Type} [Fintype A] {a x y t : ℝ}

def Grid (R : Rule levels a A) (x y h : ℝ) :=
  Separated (beats a) h ∧ ∀ m < (beats a).card, point x h m ∈ Set.Ico x y ∧
    ∃ k, R.time k = point x h m ∧ 1/555770 ≤ R.prob k

theorem floor_bound {n : ℕ} (v : n ≤ 745) :
    (1:ℝ)/555770 ≤ 1/(745*((n:ℝ)+1)) := by
  have c : (n:ℝ) ≤ 745 := by exact_mod_cast v
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem schedule (j : a ≠ 0) (w : x < y) (t : ℝ) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (h : ℝ),
      Fintype.card A ≤ 1491 ∧ Function.Injective R.time ∧ 0 < h ∧ Grid R x y h ∧
        ∃ k, R.time k = t ∧ 1/555770 ≤ R.prob k := by
  obtain ⟨h,p,l,u⟩ := spacing (beats a) (beats a).card w
  let S := (range (beats a).card).image (point x h)
  have c : S.card ≤ 745 := card_image_le.trans ((card_range _).le.trans (clock_count a))
  obtain ⟨V,g,R,v,e,r⟩ := prescribed j S t
  have present (s : ℝ) (z : s ∈ insert t S) : ∃ k, R.time k = s ∧ 1/555770 ≤ R.prob k := by
    obtain ⟨k,q,d⟩ := r s z
    exact ⟨k,q,(floor_bound c).trans d⟩
  refine ⟨V,g,R,h,by omega,e,p,⟨l,fun m b => ⟨u m b,?_⟩⟩,present t (mem_insert_self ..)⟩
  exact present _ (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr b)))

theorem Grid.uniform {R : Rule levels a A} (u : Grid R x y h)
    {p q : ℝ → ℝ} (v : Limited (beats a) p) (w : Limited (beats a) q)
    {ε : ℝ} (g : ∀ k, R.time k ∈ Set.Ico x y → 1/555770 ≤ R.prob k →
      |p (R.time k) - q (R.time k)| ≤ ε) (t : ℝ) :
    |p t - q t| ≤ conditionNumber (beats a) h * ε := by
  apply stable u.1 (v.sub w) x _ t
  intro m z
  obtain ⟨r,k,f,b⟩ := u.2 m z
  rw [← f] at r
  simpa only [f] using g k r b

end ClockNetwork.Onset
