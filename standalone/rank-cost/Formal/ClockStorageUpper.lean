import Formal.ClockStorageBinary

/-!
Apply the 28-energy construction to any sharp binary question
commuting with the free law. Uniform fallback is a fair coin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Reservoir
variable {K F P : Operator X} (a : ℝ)
variable (s : SymmetricOp K) (h : ∀ t, Spectrum.Level K t → ∃ i, t=Spectrum.levels i)
variable (f : SymmetricOp F) (w : Commute F K) (b : Sharp P) (c : Commute F P)

theorem widen {H P : Operator X} {r : Reference Y} {ε t : ℝ}
    (g : reads H P r ε) (k : ε ≤ t) : reads H P r t := by
  obtain ⟨T,p,q,m⟩ := g
  exact ⟨T,p,q,fun u => (m u).trans (mul_le_mul_of_nonneg_right k (weight_nn _))⟩

include s h f w b c
theorem build (n : ℕ) [NeZero n] : reads (F+(a:ℂ) • K) P (Compressed.packed n a)
    (Reservoir.error n 2/2) := by
  have q : SymmetricOp (F+(a:ℂ) • K) := by
    intro u v
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Selection.dot_add_r,Universal.dot_plus,
      Selection.dot_scale_r,Selection.dot_scale_l,Complex.conj_ofReal,f u v,s u v]
  have m := (Compressed.embed n a).reproduce q
    (Grouped.fixed_law n a K F s h f w _ (binary b) (respects c))
  obtain ⟨T,l,k,v⟩ := realizes _ _ m 0
  refine ⟨T,l,k,?_⟩
  intro u
  rw [v,show choice P 0 = P by simp [choice]]
  exact Storage.diluted b n u

theorem upper {ε : ℝ} (i : 0 < ε) (j : ε ≤ 1/2) :
    let n := Reservoir.length 2 (2*ε)
    letI : NeZero n := ⟨(length_pos 2 _ (by positivity : 0 < 2*ε) (by linarith)).ne'⟩
    reads (F+(a:ℂ) • K) P (Compressed.packed n a) ε ∧
    (Fintype.card (Compressed.Bin n a):ℝ) * ε^9 ≤ 40230*10^9 := by
  dsimp only
  have i' : 0 < 2*ε := by positivity
  have j' : 2*ε ≤ 1 := by linarith
  letI : NeZero (Reservoir.length 2 (2*ε)) := ⟨(length_pos 2 _ i' j').ne'⟩
  refine ⟨widen (build a s h f w b c _) ?_,?_⟩
  · linarith only [(tolerance 2 _ i' j').1]
  have z := Compressed.ninth a 2 _ i' j'
  push_cast at z
  linarith only [z]

end ClockNetwork.Storage
