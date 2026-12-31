import SliceMulti
import SlicePhysical

/-! # Joint solutions on the common patch of independent frames -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {N M : X → ℝ} {B C : X → X} {A D : Surface}
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {h : ℝ}
  {Ψ : ↥(domain (chart F i₀) S E)}

/-- The simultaneous constraints, with regular lapse and shift at every test site. -/
def Solution (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ)
    (Ψ : ↥(domain (chart F i₀) S E)) : Prop :=
  ∀ {N : X → ℝ} {B : X → X} (hn : Regular S ℝ N) (hb : Regular S X B),
    gen F i₀ P h hn hb Ψ = 0

/-- The i-th projected section as a test for its own geometry. -/
def piece (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (i : ι)
    (Ψ : ↥(domain (chart F i₀) S E)) : ↥(domain (chart F i) S E) := by
  have he : Test (chart F i₀) S (fun A => P i (Ψ.val A)) := post_test (P i) Ψ.property
  exact ⟨fun A => P i (Ψ.val A),⟨@he.smooth,@he.first⟩⟩

theorem piece_generator (i : ι) (hn : Regular S ℝ N) (hb : Regular S X B) :
    (generator E h (Direction.deform (chart F i) hn hb) (piece F i₀ P i Ψ)).val =
      (branch F i₀ E i h hn hb (post (chart F i₀) S (P i) Ψ)).val := rfl

/-- Solving each projected equation suffices with no conditions on the weights. -/
theorem Solution.of_pieces
    (hs : ∀ i, ADM.Slice.Solution h (piece F i₀ P i Ψ)) : Solution F i₀ P h Ψ := by
  intro N B hn hb
  rw [gen_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold branch
  rw [post_generator]
  apply Subtype.ext
  have he := congrArg (fun Φ : ↥(domain (chart F i) S E) => Φ.val) (hs i hn hb)
  exact he

/-- Constant sections solve every branch separately, including at zero ℏ. -/
theorem Solution.constant (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (S : Finset X)
    (h : ℝ) (v : E) :
    Solution F i₀ P h (⟨fun _ => v,Test.const _ _ v⟩ : ↥(domain (chart F i₀) S E)) :=
  Solution.of_pieces fun i => ADM.Slice.Solution.constant _ S h (P i v)

/-- The connectivity relation only uses the common open domain. -/
theorem Solution.of_connected (hh : h ≠ 0)
    (he : ∀ {A D}, Connected (chart F i₀) S A D → Ψ.val A = Ψ.val D) :
    Solution F i₀ P h Ψ := by
  refine Solution.of_pieces fun i => (ADM.Slice.Solution.iff_connected hh).mpr ?_
  intro A D hc
  exact congrArg (P i) (he hc)

section Partition
variable [DecidableEq ι] (hp : ∀ i j, P i * P j = if i = j then P i else 0)
  (ht : ∑ i, P i = 1)

theorem Solution.projected (hs : Solution F i₀ P h Ψ)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0) (i : ι) :
    ADM.Slice.Solution h (piece F i₀ P i Ψ) := by
  intro N B hn hb
  apply Subtype.ext
  rw [piece_generator i hn hb,← select F i₀ P h hn hb hp i Ψ,hs hn hb,map_zero]
  rfl

include hp in
theorem Solution.iff_pieces :
    Solution F i₀ P h Ψ ↔ ∀ i, ADM.Slice.Solution h (piece F i₀ P i Ψ) :=
  ⟨fun hs => hs.projected hp, Solution.of_pieces⟩

theorem Solution.piece_connected (hs : Solution F i₀ P h Ψ) (hh : h ≠ 0)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0) (i : ι)
    (hc : Connected (chart F i₀) S A D) : P i (Ψ.val A) = P i (Ψ.val D) :=
  ADM.Slice.Solution.connected (f:=chart F i) (Φ:=piece F i₀ P i Ψ) (hs.projected hp i) hh hc

theorem Solution.connected (hs : Solution F i₀ P h Ψ) (hh : h ≠ 0)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0) (ht : ∑ i, P i = 1)
    (hc : Connected (chart F i₀) S A D) : Ψ.val A = Ψ.val D := by
  have he : (∑ i, P i) (Ψ.val A) = (∑ i, P i) (Ψ.val D) := by
    rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hs.piece_connected hh hp i hc
  rw [ht] at he
  exact he

theorem Solution.iff_connected (hh : h ≠ 0)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0) (ht : ∑ i, P i = 1) :
    Solution F i₀ P h Ψ ↔ ∀ {A D}, Connected (chart F i₀) S A D → Ψ.val A = Ψ.val D :=
  ⟨fun hs _ _ => hs.connected hh hp ht, fun he => Solution.of_connected hh he⟩

end Partition

#print axioms Solution.constant
#print axioms Solution.iff_pieces
#print axioms Solution.piece_connected
#print axioms Solution.iff_connected
end ADM.Slice.Multi
