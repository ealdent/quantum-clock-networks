import Formal.ClockTrialsUnknown

/-!
With any finite number of channels, a sign test with a
pointwise advantage, even at input-dependent horizons, is
equivalent to arbitrary confidence on one fixed short grid.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
open SpectralDirection
variable {I : Type} [Fintype I] {ω : I → ℝ} {c : I → ℂ} {label : I → J} {p : Table J}
variable {N : ℕ} {h : ℝ} {P : ℝ × Bool → Y}

variable [Fintype J]

omit [Fintype J] in
theorem Factors.stable (l : Factors ω c P) (r : Expansion label ω c p)
    (w : Enough label N) (q : Resolved label ω h) :
    Stable (oriented p) P (questions J N h) := by
  obtain ⟨g,y,a|b⟩ := l
  · obtain ⟨D,ε,e,d⟩ := sufficient r w q a
    refine ⟨fun x => g (D fun j k => x (j,k)),ε,e,fun x z m => ?_⟩
    rw [y x]
    exact congrArg g (d x.1 x.2 _ (fun j k => m (j,k)))
  refine ⟨fun _ => g true,1,one_pos,fun x _ _ => ?_⟩
  rw [y x]
  cases x.2
  · exact b
  rfl

theorem classify (r : Expansion label ω c p) (v : Valid p)
    (w : Enough label N) (q : Resolved label ω h) (P : ℝ × Bool → Y) :
    (Better (oriented p) P ↔ Factors ω c P) ∧
    (Reliable (oriented p) P (questions J N h) ↔ Factors ω c P) := by
  have b (l : Factors ω c P) := ClockTrials.stable (valid v) (l.stable r w q)
  exact ⟨⟨factor r v,fun c => (b c).better⟩,⟨fun a => factor r v a.better,b⟩⟩

omit [Fintype J] in
theorem direction (r : Expansion label ω c p) (v : Valid p) :
    Better (oriented p) Prod.snd ↔ Witness ω c := by
  constructor
  · intro x
    obtain ⟨g,d,e|a⟩ := factor r v x
    · exact e
    exact (Ne.symm Bool.false_ne_true ((d (0,true)).trans (a.trans (d (0,false)).symm))).elim
  intro a
  obtain ⟨h,_,q,_⟩ := steps r (Fintype.card I) one_pos
  let z : I × Fin (Fintype.card I) → J × ℝ :=
    fun l => (label l.1,l.2.val*h)
  have m : Stable (oriented p) Prod.snd z := by
    obtain ⟨D,ε,e,k⟩ := sufficient r (enough label) q a
    refine ⟨fun y => D (fun j i => if b : ∃ i, label i = j then y (b.choose,i) else 0),
      ε,e,fun x y b => k x.1 x.2 _ (fun j i => ?_)⟩
    split
    next d =>
      have p' := b (d.choose,i)
      simpa only [read,z,oriented,d.choose_spec,SpectralDirection.sample] using p'
    next d =>
      have l : group label j = ∅ := by
        ext
        simp only [group,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        exact fun e => d ⟨_,e⟩
      have g (s : ℝ) : p j s = 0 :=
        Complex.ofReal_eq_zero.mp (by rw [r.formula,l]; simp [Onset.signal])
      simp [SpectralDirection.sample,SpectralDirection.offset,g,e.le]
  exact (stable (valid v) m).better

end ClockNetwork.ClockTrials
