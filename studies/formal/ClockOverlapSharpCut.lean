import Formal.ClockOverlapRoute

/-! Reachability certifies both necessity and sufficiency. Apply
the cut argument to a maximizer to get the sharp upper endpoint,
including zero, for any real weights. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

variable {c J : Table V} {o : V} {yes : V → Prop}

theorem exhausted (f : Free c J) (s : ¬Bypass c J o yes) :
    score o yes J = cost o yes (Reach c J o yes) c := by
  apply exact_cut f
  intro i j k
  apply le_antisymm (f.le _ _)
  by_contra! a
  obtain ⟨u,v⟩ := k
  apply v
  by_cases t : i = o
  · subst i
    rw [tag,if_pos rfl] at u
    by_cases w : j = o
    · subst j
      simp [tag,u]
    rw [tag,if_neg w]
    exact .first w u a
  rw [tag,if_neg t] at u
  by_cases w : j = o
  · subst j
    rw [tag,if_pos rfl]
    by_contra b
    exact s ⟨i,u,b,a⟩
  rw [tag,if_neg w]
  exact .next u w a

theorem bypass_iff (f : Free c J) :
    Bypass c J o yes ↔ ∃ K, Free c K ∧ score o yes J < score o yes K := by
  refine ⟨bypass_gain f,?_⟩
  rintro ⟨K,u,p⟩
  by_contra k
  rw [exhausted f k] at p
  exact (bound u o yes _).not_gt p

def fee (o : V) (yes : V → Prop) (c : Table V) :=
  ⨅ S : V → Prop, cost o yes S c

theorem sharp (a : Nonneg c) (o : V) (yes : V → Prop) :
    ∃ J S, Free c J ∧ score o yes J = fee o yes c ∧ fee o yes c = cost o yes S c := by
  obtain ⟨J,f,k⟩ := maximum a o yes
  have e : ¬Bypass c J o yes := by
    intro b
    obtain ⟨K,u,p⟩ := bypass_gain f b
    exact (k K u).not_gt p
  have q := exhausted f e
  have l := bound f o yes
  have b : BddBelow (Set.range (fun S => cost o yes S c)) :=
    ⟨_,by rintro _ ⟨s,rfl⟩; exact l s⟩
  have z : score o yes J = fee o yes c :=
    le_antisymm (le_ciInf l) ((ciInf_le b (Reach c J o yes)).trans_eq q.symm)
  exact ⟨J,_,f,z,z.symm.trans q⟩

theorem cheapest (a : Nonneg c) (o : V) (yes S : V → Prop) :
    fee o yes c ≤ cost o yes S c := by
  obtain ⟨J,_,f,e,_⟩ := sharp a o yes
  exact e ▸ bound f o yes S

theorem at_most (a : Nonneg c) (f : Free c J) (o : V) (yes : V → Prop) :
    score o yes J ≤ fee o yes c := by
  obtain ⟨_,S,_,_,e⟩ := sharp a o yes
  exact (bound f o yes S).trans_eq e.symm

end ClockNetwork.Overlap.Network
