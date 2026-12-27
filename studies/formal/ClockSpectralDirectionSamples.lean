import Formal.ClockSpectralDirectionChannels

/-!
Extraction by finite differences uses only the largest
channel size. Lines in different channels may coincide.
The error multiplier depends on the chosen spacing.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}
open Onset
variable {label : I → J} {p : J → ℝ → ℝ} {t h : ℝ} {f : Bool}
variable {N : ℕ} {u : ℝ} {g : Bool}

def Enough (label : I → J) (N : ℕ) := ∀ j, (group label j).card ≤ N

def Resolved (label : I → J) (ω : I → ℝ) (h : ℝ) :=
  ∀ j, Set.InjOn (fun i => rotation (ω i) h) (group label j)

omit [Fintype I] in
def sample (p : J → ℝ → ℝ) (N : ℕ) (h t : ℝ) (f : Bool) (j : J) (k : Fin N) :=
  offset p t f j (k.val*h)

theorem steps (r : Expansion label ω c p) (N : ℕ) {W : ℝ} (pW : 0 < W) :
    ∃ h : ℝ, 0 < h ∧ Resolved label ω h ∧ ∀ k : Fin N, k.val*h ∈ Set.Ico 0 W := by
  obtain ⟨h,x,g,y⟩ := Onset.spacing (univ.image ω) N pW
  refine ⟨h,x,?_,fun k => ?_⟩
  · intro j i a k b e
    exact r.distinct j a b (g (mem_image_of_mem _ (mem_univ i))
      (mem_image_of_mem _ (mem_univ k)) e)
  simpa [Onset.point] using y k.val k.isLt

theorem coefficient_bound (r : Expansion label ω c p) (w : Enough label N)
    (q : Resolved label ω h) (i : I) :
    ∃ K : ℝ, 0 < K ∧ ∀ t u f g ε,
      (∀ j k, |sample p N h t f j k - sample p N h u g j k| ≤ ε) →
        ‖amplitudes ω c t f i - amplitudes ω c u g i‖ ≤ K*ε := by
  let j := label i
  have a : i ∈ group label j := by simp [group,j]
  have m : ∀ k ∈ (group label j).erase i, rotation (ω i) h ≠ rotation (ω k) h :=
    fun k b e => (mem_erase.mp b).1 (q j (mem_erase.mp b).2 a e.symm)
  obtain ⟨L,K,l,s,d⟩ := LampDirection.remove _ (notMem_erase _ _) m
  rw [card_erase_add_one a] at s
  rw [insert_erase a] at d
  refine ⟨K,l,fun t u f g ε e => ?_⟩
  rw [← d (amplitudes ω c t f),← d (amplitudes ω c u g)]
  apply s
  intro k b
  rw [LampDirection.grid,LampDirection.grid,← series r,← series r,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact e j ⟨k,b.trans_le (w j)⟩

end ClockNetwork.SpectralDirection
