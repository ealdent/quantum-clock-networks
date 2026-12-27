import Formal.ClockInterveneObserved
import Formal.ClockInterveneFlash

/-! One pair of m-level clocks and one independent meter pair. Exactly m outside dimensions are necessary and sufficient for an exact stationary fit, even without repeating the input. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
open scoped Classical
open Bridge Harmonics
variable {m l : ℕ}
variable [NeZero m] {Z : Type} [Fintype Z] (R : Z → ℝ)

def reproduces (m l : ℕ) [NeZero m] :=
  equipment P Q R (tick m) F (response m) (proposed m (l := l))

theorem sample (h : reproduces R m l) :
    ∃ (A : Type) (_ : Fintype A) (H K : A → ℝ) (r W : Table (A × Z)),
    State r ∧ Invariant (sumLaw (fun x => H x + K x) R) r ∧
    Positive W ∧ ∀ i : Fin l, Harmonics.chance H K (tick m) r W i.val =
      if m ∣ i.val then 1/((m:ℝ)*m) else 0 := by
  obtain ⟨X,D,a,b,E,G,r,V,L,s,z,j,_,g⟩ := h
  obtain ⟨σ,W,u,v,f,e⟩ := pull_event P Q E G R (tick m) s z j (response m) (true,true)
  refine ⟨_,inferInstance,_,_,σ,W,u,v,f.yes,?_⟩
  intro i
  rw [e l i,g,on_diagonal]

theorem need (h : reproduces R m l) (a : m ≤ l) :
    m ≤ Fintype.card Z := by
  obtain ⟨A,b,H,K,r,W,s,v,p,z⟩ := sample R h
  have n := NeZero.pos m
  have g := z ⟨0,by omega⟩
  simp only [dvd_zero,if_true] at g
  apply size H K R (tick m) s v p (m := m)
  · rw [g]; positivity
  intro j u k
  exact (z ⟨j,by omega⟩).trans (if_neg (Nat.not_dvd_of_pos_of_lt u k))

theorem structure_needed (h : reproduces R m l) (a : 0 < l)
    (b : 2*Fintype.card Z ≤ l) : contains R (tick m) m := by
  obtain ⟨A,i,H,K,r,W,s,v,p,z⟩ := sample R h
  have n := NeZero.pos m
  have g := z ⟨0,a⟩
  simp only [dvd_zero,if_true] at g
  apply phase_set H K R (tick m) s v p
  · rw [g]; positivity
  exact fun j d u => (z ⟨j,by omega⟩).trans (if_neg u)

omit [NeZero m] in
theorem lattice : periodic (P+Q) (tick m) m (target m) := by
  intro x y h
  have e : x.1 = x.2 := by
    by_contra g
    simp [target,outer,wavePair,g] at h
  refine ⟨x.1.val,?_⟩
  congr 1
  simp only [tick,P,Q,e,Pi.add_apply]
  ring

theorem minimum (l : ℕ) (a : m ≤ l) (k : ℕ) :
    fits P Q (tick m) F (response m) (proposed m (l := l)) k ↔ m ≤ k := by
  constructor
  · rw [by_size]
    rintro ⟨Z,i,E,g,h⟩
    exact (need E h a).trans g
  intro b
  have u : tick m ≠ 0 := div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne _))
  obtain ⟨f,c⟩ := choose_register _ u (lattice (m := m))
  obtain ⟨r,U,j,V,L,y,z,i,w,x⟩ := stationary_copy P Q F _ (show State (target m) from pair_valid) (show State (target m) from pair_valid) _ _ c
  refine ⟨_,Fin m,U,_,_,j,link (P + Q) (Ladder.level (tick m)) f,0,
    fun i => -Ladder.level (tick m) i,r,V,L,by simpa using b,y,?_,i,?_,?_⟩
  · rw [add_zero]; exact z
  · rw [add_zero]; exact w
  intro q
  have g := (x l q).2
  rw [timing] at g
  funext o
  simp only [proposed,Bridge.law,Detector.output,Bridge.first,Pi.zero_apply,add_zero]
  exact congrArg Complex.re (g _ (fixed o))
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
