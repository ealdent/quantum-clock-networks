import Formal.ClockLotListLower

/-!
The first m geometric steps force the worst cap among all lists of size at most m for the four alternating populations. The cap saturates at seven steps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotList
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LotFrame (Physical Reads)
open LagMoment (Terms)
open scoped Real
variable {a e m n k : ℕ} {δ : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def cost (m : ℕ) := min 15 (2*((m-1)/2)+9)

theorem nested {l : m ≤ 7} {b : k ≤ 7} (s : m ≤ k) :
    first m l δ ⊆ first k b δ := by
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castLE s,rfl⟩

theorem full : first 7 le_rfl δ = steps δ := by
  ext t
  exact ⟨fun ⟨i,r⟩ => ⟨i,r⟩,fun ⟨i,r⟩ => ⟨i,r⟩⟩

theorem test (l : m ≤ 7) (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) :
    (first m l δ).Finite ∧ (first m l δ).ncard = m ∧ first m l δ ⊆ Set.Ioo (0:ℝ) π := by
  refine ⟨Set.finite_range _,?_,fun t r => short u (full ▸ nested (b:=le_rfl) l r)⟩
  have g : Function.Injective (gap δ) := by
    intro i j e
    have h := (SevenSteps.range u i).2
    rw [e,(SevenSteps.range u j).2] at h
    have q := mul_left_cancel₀ u.1.ne' h.symm
    have z : SevenSteps.value i = SevenSteps.value j := by exact_mod_cast q
    exact (show ∀ i j, SevenSteps.value i = SevenSteps.value j → i = j by decide) i j z
  have a : Function.Injective (fun i : Fin m => gap δ (i.castLE l)) := by
    exact fun x y h => Fin.ext (congrArg (fun j : Fin 7 => j.val) (g h))
  rw [first,Set.ncard_range_of_injective a,Nat.card_fin]

theorem upper (v : T ⊆ Set.Ioo (0:ℝ) π) (f : T.Finite) (b : T.ncard ≤ m)
    (h : cost m ≤ n) : Physical family T n := by
  unfold cost at h
  rcases min_le_iff.mp h with a|a
  · obtain ⟨G,c,w,z⟩ := LotFrame.one ((BlindCost.quartet n).2.mpr a)
    exact ⟨G,c,w,fun p r t y => z p r t (v y)⟩
  obtain ⟨G,c,w,z⟩ := LotSign.quartet (i:=(m-1)/2) f v (by omega)
  exact ⟨G,fun i => (c i).trans a,w,z⟩

theorem necessary (v : T ⊆ Set.Ioo (0:ℝ) π) (c : T.Nonempty) (w : Reads family T n) :
    9 ≤ n := by
  obtain ⟨t,b⟩ := c
  have p := LotFrame.known (LotFrame.necessary valid ⟨_,(listed 0).1⟩ v ⟨_,b⟩ w) b
  have d : PortCut.Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [PortCut.Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  have j := (PortCut.sign_count d n).mp p
  norm_num [PortCut.changes,PortCut.side] at j
  exact j

theorem restrict {U : Set ℝ} (w : Reads family T n) (r : U ⊆ T) :
    Reads family U n := by
  obtain ⟨G,c,h⟩ := w
  exact ⟨G,c,fun p a t b => h p a t (r b)⟩

theorem lower (x : 0 < m) (l : m ≤ 7) (u : δ ∈ Set.Ioc (0:ℝ) (1/64))
    (r : Reads family (first m l δ) n) : cost m ≤ n := by
  unfold cost
  by_cases h : 7 ≤ m
  · have w := restrict r (nested (l:=le_rfl) h)
    rw [full] at w
    exact min_le_of_left_le ((LotFrame.seven u n).1.mp w)
  by_cases y : 5 ≤ m
  · have z := bound quintet (by decide) (by decide) u (restrict r (nested y))
    omega
  by_cases s : 3 ≤ m
  · have z := bound triple (by decide) (by decide) u (restrict r (nested s))
    omega
  haveI := NeZero.of_pos x
  have q := necessary (test l u).2.2 ⟨_,Set.mem_range_self 0⟩ r
  omega

theorem exam (x : 0 < m) (l : m ≤ 7) (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) (n : ℕ) :
    (Reads family (first m l δ) n ↔ cost m ≤ n) ∧
    (Physical family (first m l δ) n ↔ cost m ≤ n) := by
  obtain ⟨f,b,v⟩ := test l u
  have z : cost m ≤ n → Physical family (first m l δ) n := upper v f b.le
  exact ⟨⟨lower x l u,fun h => LotFrame.forget (z h)⟩,
    ⟨fun r => lower x l u (LotFrame.forget r),z⟩⟩

theorem worst (x : 0 < m) (n : ℕ) :
    ((∀ T : Set ℝ, T ⊆ Set.Ioo (0:ℝ) π → T.Finite → T.ncard ≤ m →
      Reads family T n) ↔ cost m ≤ n) ∧
    ((∀ T : Set ℝ, T ⊆ Set.Ioo (0:ℝ) π → T.Finite → T.ncard ≤ m →
      Physical family T n) ↔ cost m ≤ n) := by
  let l := min_le_right m 7
  have u : (1:ℝ)/64 ∈ Set.Ioc (0:ℝ) (1/64) := by norm_num
  obtain ⟨f,b,v⟩ := test l u
  have e : cost (min m 7) = cost m := by unfold cost;omega
  have r := exam (by omega) l u n
  rw [e] at r
  exact ⟨⟨fun h => r.1.mp (h _ v f (b.le.trans (min_le_left _ _))),
    fun h _ a g c => LotFrame.forget (upper a g c h)⟩,
    ⟨fun h => r.2.mp (h _ v f (b.le.trans (min_le_left _ _))),
      fun h _ a g c => upper a g c h⟩⟩

end ClockNetwork.LotList
