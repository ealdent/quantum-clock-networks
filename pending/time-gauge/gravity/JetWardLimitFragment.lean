import JetWardLimitBlock

/-!
# Cutting a finite tuple into separated groups

One near and one far slot leave an open gap. Each still-unclassified
smear is the sum of a near and a far piece, using two interior radii so
a nonempty gap survives in both terms.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Ordered
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1750000

variable {ι : Type} [DecidableEq ι] {o j : ι}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E} {S : Finset ι} {b u : R} {r t : ℝ}

def Vanish (T : Net ι E) (f : ι → R) : Prop := Fades fun n => T n f

theorem vanishing_split {f : ι → R} (k : ι) (a : R)
    (ha : Vanish T (Function.update f k a))
    (hb : Vanish T (Function.update f k (f k-a))) : Vanish T f := by
  have he (n : ℕ) :
      T n (Function.update f k a) + T n (Function.update f k (f k-a)) = T n f := by
    rw [← MultilinearMap.map_update_add,add_sub_cancel,Function.update_eq_self]
  simpa only [Vanish,he] using Fades.add ha hb

/-- The active slots lie in the one set of b and the spectators in the zero set. -/
def Split (S : Finset ι) (b : R) (f : ι → R) : Prop :=
  (∀ i ∈ S, b*f i = f i) ∧ (∀ i ∉ S, b*f i = 0)

theorem Split.cut {f : ι → R} (hs : Split S b f) (k : ι) (a : R) :
    Split S b (Function.update f k (a*f k)) := by
  constructor
  · intro i hi
    by_cases he : i = k
    · subst i
      rw [Function.update_self,mul_left_comm,hs.1 _ hi]
    rw [Function.update_of_ne he,hs.1 _ hi]
  · intro i hi
    by_cases he : i = k
    · subst i
      rw [Function.update_self,mul_left_comm,hs.2 _ hi,mul_zero]
    rw [Function.update_of_ne he,hs.2 _ hi]

theorem Split.rest {f : ι → R} (hs : Split S b f) (k : ι) (a : R) :
    Split S b (Function.update f k (f k-a*f k)) := by
  rw [show f k-a*f k = (1-a)*f k by ring]
  exact hs.cut k _

theorem Split.refine {f : ι → R} (hs : Split S b f) (hr : 0 ≤ r) (ht : r < t)
    (hu : ∀ k ∈ S, Near u r (f k) ∨ Far u t (f k)) :
    ∃ K ⊆ S, Split K (b*gate u r t) f ∧
      (∀ k ∈ S, Near u r (f k) → k ∈ K) ∧ (∀ k ∈ S, Far u t (f k) → f k ≠ 0 → k ∉ K) := by
  classical
  let K := S.filter fun k => Near u r (f k)
  refine ⟨K,Finset.filter_subset _ _,⟨?_,?_⟩,fun k hk h => Finset.mem_filter.mpr ⟨hk,h⟩,?_⟩
  · intro k hk
    obtain ⟨hk,hnear⟩ := Finset.mem_filter.mp hk
    rw [mul_assoc,hnear.fixed hr ht,hs.1 _ hk]
  · intro k hk
    by_cases he : k ∈ S
    · have hf := (hu k he).resolve_left (fun h => hk (Finset.mem_filter.mpr ⟨he,h⟩))
      rw [mul_assoc,hf.zero hr ht,mul_zero]
    rw [mul_comm b,mul_assoc,hs.2 _ he,mul_zero]
  · intro k _ hfar hne hk
    have hn := (Finset.mem_filter.mp hk).2
    exact hne ((hn.fixed hr ht).symm.trans (hfar.zero hr ht))

/-- Remaining smears may connect both regions. Fragmentation reduces to
tuples which are entirely classified, without regularity of a limiting kernel. -/
theorem fragment
    (finish : ∀ r t : ℝ, 0 ≤ r → r < t → ∀ f, Split S b f →
      Near u r (f o) → Far u t (f j) →
      (∀ k ∈ S, Near u r (f k) ∨ Far u t (f k)) → Vanish T f)
    (U : Finset ι) (ho : o ∉ U) (hj : j ∉ U)
    (hr : 0 ≤ r) (ht : r < t) (f : ι → R) (hs : Split S b f)
    (hn : Near u r (f o)) (hf : Far u t (f j))
    (hc : ∀ k ∈ S, k ∉ U → Near u r (f k) ∨ Far u t (f k)) : Vanish T f := by
  induction U using Finset.induction_on generalizing f r t with
  | empty => exact finish _ _ hr ht f hs hn hf (fun k h => hc k h (Finset.notMem_empty k))
  | @insert k U hk ih =>
    have ho' : o ≠ k ∧ o ∉ U := by simpa using ho
    have hj' : j ≠ k ∧ j ∉ U := by simpa using hj
    let l := (2*r+t)/3
    let p := (r+2*t)/3
    have hl : r < l := by unfold l; linarith
    have hm : l < p := by unfold l p; linarith
    have hp : p < t := by unfold p; linarith
    let a := gate u l p
    apply vanishing_split k (a*f k)
    · apply ih ho'.2 hj'.2 (hr.trans (hl.trans hm).le) hp _ (hs.cut k a)
      · rw [Function.update_of_ne ho'.1]
        exact hn.mono (hl.trans hm).le
      · rw [Function.update_of_ne hj'.1]
        exact hf
      intro i hi hi'
      by_cases e : i = k
      · subst i
        rw [Function.update_self]
        exact .inl (gate_near (hr.trans hl.le) hm _ _)
      rw [Function.update_of_ne e]
      exact (hc i hi (by simp [e,hi'])).imp_left fun h => h.mono (hl.trans hm).le
    · apply ih ho'.2 hj'.2 hr hl _ (hs.rest k a)
      · rw [Function.update_of_ne ho'.1]
        exact hn
      · rw [Function.update_of_ne hj'.1]
        exact hf.mono (hm.trans hp).le
      intro i hi hi'
      by_cases e : i = k
      · subst i
        rw [Function.update_self]
        exact .inr (gate_far (hr.trans hl.le) hm _ _)
      rw [Function.update_of_ne e]
      exact (hc i hi (by simp [e,hi'])).imp_right fun h => h.mono (hm.trans hp).le

#print axioms Split.refine
#print axioms fragment
end ADM.Quantum.JetWard.Regulated.Ordered
