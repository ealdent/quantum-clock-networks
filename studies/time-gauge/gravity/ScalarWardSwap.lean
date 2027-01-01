import ScalarWardRepeated
import ScalarWardWords

/-!
# Bounded commutators suffice at degree four

Testing H(f)²H(g)H(k) on drifts fixing f and g forces the symmetric
part of the first two slots to vanish, with no moment assumptions.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable (A : Scheme E)

def repeated (f : R) : PairNet E := fun n =>
  LinearMap.mk₂ ℝ (fun g k => (A n).word [f,f,g,k])
    (by intros; simp [Stage.word]) (by intros; simp [Stage.word])
    (by intros; simp [Stage.word]) (by intros; simp [Stage.word])

theorem repeated_apply (f g k : R) (n : ℕ) :
    repeated A f n g k = (A n).word [f,f,g,k] := rfl

theorem parabola (g : R) : Quadratic (fun f n => repeated A f n g) := by
  intro f u k n
  simp only [repeated_apply,Stage.word,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  abel

def Tangent (A : Scheme E) : Prop :=
  ∀ f g : R, ∀ X : Drift, act X f = 0 → act X g = 0 →
    Row (fun n => repeated A f n g) X

variable {A}

theorem Weak.tangent (hs : Weak A 4) : Tangent A := by
  intro f g X hf hg p k
  obtain ⟨D,hd⟩ := hs (p • X)
  have e := hd.diag (((hd.letter f).mul (hd.letter f) (by decide)).mul
    ((hd.letter g).mul (hd.letter k) (by decide)) (by decide))
  have hn (h : R) (hh : act X h = 0) : normal A (act (p • X) h) = 0 := by
    rw [act_smul,hh,mul_zero]
    funext n
    exact map_zero _
  rw [hn f hf,hn g hg,zero_mul,mul_zero,add_zero,zero_mul,zero_add,zero_mul,zero_add,
    act_smul] at e
  exact e

namespace Tangent
variable (hs : Tangent A)
include hs

theorem square (f g k : R) : Fades (fun n => (A n).word [f,f,g,k]) :=
  Repeated.vanish (Q:=repeated A) ⟨parabola A,hs⟩ f g k

theorem symmetric (f g h k : R) :
    Fades (fun n => (A n).word [f,g,h,k] + (A n).word [g,f,h,k]) := by
  have hh := ((hs.square (f+g) h k).sub (hs.square f h k)).sub (hs.square g h k)
  convert hh using 1
  funext n
  simp only [Stage.word,map_add,LinearMap.add_apply]
  abel

theorem twice (f g h k : R) :
    Fades (fun n => ((A n).word [f,g,h,k] + (A n).word [f,g,h,k]) -
      (A n).bracket f g ((A n).word [h,k])) := by
  convert hs.symmetric f g h k using 1
  funext n
  simp only [Stage.word,Stage.bracket_apply]
  abel

theorem cap (hc : Second A 2) : WordCap A 4 := by
  intro v hv
  obtain ⟨f,g,h,k,rfl⟩ : ∃ f g h k : R, v = [f,g,h,k] := by
    rcases v with _|⟨f,_|⟨g,_|⟨h,_|⟨k,_|⟨l,v⟩⟩⟩⟩⟩ <;> simp at hv
    exact ⟨_,_,_,_,rfl⟩
  obtain ⟨B,hB,b⟩ := hc f g [h,k] rfl
  have hd := hs.twice f g h k
  unfold Fades at hd
  obtain ⟨C,hC⟩ := hd.bddAbove_range
  have c (n : ℕ) : ‖(A n).word [f,g,h,k] + (A n).word [f,g,h,k] -
      (A n).bracket f g ((A n).word [h,k])‖ ≤ C := hC (Set.mem_range_self n)
  refine ⟨C+B,add_nonneg ((norm_nonneg _).trans (c 0)) hB,fun n => ?_⟩
  have hh := (norm_sub_norm_le ((A n).word [f,g,h,k] + (A n).word [f,g,h,k])
    ((A n).bracket f g ((A n).word [h,k]))).trans (c n)
  rw [← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
  linarith only [hh,b n,norm_nonneg ((A n).word [f,g,h,k])]
end Tangent

/-- The two bounds are equivalent under just the repeated-profile tests. -/
theorem cap_iff (hs : Tangent A) : Second A 2 ↔ WordCap A 4 :=
  ⟨hs.cap,WordCap.second⟩

theorem fourth (hc : Second A 2) (hr : Smeared A) (hs : Weak A 4)
    (hd : WeakAt A 3 3) (v : List R) (hv : v.length = 4) :
    Fades (fun n => (A n).word v) :=
  Depth.all_words (k:=3) (hs.tangent.cap hc) hr (fun u => hs (u • axis 0)) hd v hv

#print axioms Weak.tangent
#print axioms Tangent.symmetric
#print axioms cap_iff
#print axioms fourth
end ADM.Quantum.ScalarWard
