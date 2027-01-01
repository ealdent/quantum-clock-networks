import AlgebraicLocal
import AlgebraicWindows
import HJJetPolynomial

/-! # Every polynomial is a sum of terms admitting an unused window

The number of factors bounds the number of exceptional windows in each
term. The decomposition never takes an infinite sum or a topological
closure. All kernels below are kernels on the original polynomial space. -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ HJ.Oscillation
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

def Cover (p : Wave) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, ∀ B b : Fin n → R,
    (∀ i, b i * B i = B i) →
    (∀ i j, i ≠ j → b i * b j = 0) →
    ∀ W : Submodule ℂ Wave,
    (∀ s : Finset (Fin n), s.card ≤ d →
      ∀ q : Wave, (∀ i ∉ s, Clear (B i) q) → q ∈ W) → p ∈ W

theorem cover_seed : Cover seed :=
  ⟨0,fun _ B _ _ _ _ h => h ∅ le_rfl seed (fun i _ => seed_clear (B i))⟩

variable {p q : Wave}

theorem Cover.add (hp : Cover p) (hq : Cover q) : Cover (p+q) := by
  obtain ⟨d,hd⟩ := hp
  obtain ⟨e,he⟩ := hq
  refine ⟨d+e,fun n B b hb hdis W h => W.add_mem ?_ ?_⟩
  · exact hd n B b hb hdis W (fun s hs => h s (by omega))
  · exact he n B b hb hdis W (fun s hs => h s (by omega))

theorem Cover.scale (c : ℂ) (hp : Cover p) : Cover (c • p) := by
  obtain ⟨d,h⟩ := hp
  exact ⟨d,fun n B b hb hd W hw => W.smul_mem _ (h n B b hb hd W hw)⟩

variable {n : ℕ} {B b : Fin n → R} (hb : ∀ i, b i * B i = B i)
  (hd : ∀ i j, i ≠ j → b i * b j = 0)

include hb hd in
theorem disjoint_other {i j : Fin n} (h : i ≠ j) : b i * B j = 0 := by
  rw [← hb j,← mul_assoc,hd i j h,zero_mul]

include hb hd in
theorem disjoint_rest (j : Fin n) : (1 - ∑ i, b i) * B j = 0 := by
  rw [sub_mul,one_mul,Finset.sum_mul,Finset.sum_eq_single j,hb,sub_self]
  · exact fun i _ h => disjoint_other hb hd h
  · simp

def cut (a : L) (r : Wave) : R →+ Wave :=
  { toFun := fun f => mult (region.constant f * a) r
    map_add' := fun f g => by rw [map_add,add_mul,mult_add,LinearMap.add_apply]
    map_zero' := by rw [map_zero,zero_mul,mult_zero,LinearMap.zero_apply] }

theorem Cover.multiply (a : L) (hp : Cover p) : Cover (mult a p) := by
  obtain ⟨d,h⟩ := hp
  refine ⟨d+1,?_⟩
  intro m U c hc hj W hw
  have each (i : Fin m) : cut a p (c i) ∈ W := by
    apply h m U c hc hj (W.comap (mult (region.constant (c i) * a)))
    intro s hs r hr
    apply hw (insert i s) (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hs _))
    intro j hjs
    rw [Finset.mem_insert,not_or] at hjs
    exact (hr j hjs.2).outside (disjoint_other hc hj (Ne.symm hjs.1)) a
  have tail : cut a p (1 - ∑ i, c i) ∈ W := by
    apply h m U c hc hj (W.comap (mult (region.constant (1 - ∑ i, c i) * a)))
    intro s hs r hr
    apply hw s (by omega)
    intro j hjs
    exact (hr j hjs).outside (disjoint_rest hc hj j) a
  have bits : (∑ i, cut a p (c i)) ∈ W := W.sum_mem (fun i _ => each i)
  have e := W.add_mem tail bits
  rw [← map_sum,← map_add,sub_add_cancel] at e
  change mult (region.constant 1 * a) p ∈ W at e
  rwa [map_one,one_mul] at e

theorem cover (p : Wave) : Cover p :=
  induct_wave Cover cover_seed (fun _ _ => Cover.add) (fun c _ => Cover.scale c)
    (fun a _ => Cover.multiply a) p

theorem exhaust (W : Submodule ℂ Wave)
    (h : ∀ B : R, 0 < avg (B^2) → ∀ q, Clear B q → q ∈ W) (p : Wave) : p ∈ W := by
  obtain ⟨d,hp⟩ := cover p
  obtain ⟨U,c,hc,hj,hu⟩ := windows d
  apply hp (d+1) U c hc hj W
  intro s hs r hr
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! H
    have e : s = Finset.univ := Finset.eq_univ_of_forall H
    rw [e,Finset.card_univ,Fintype.card_fin] at hs
    omega
  exact h _ (hu i) r (hr i hi)

#print axioms cover_seed
#print axioms Cover.multiply
#print axioms cover
#print axioms exhaust
end ADM.Quantum.Algebraic
