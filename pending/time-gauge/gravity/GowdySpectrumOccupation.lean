import GowdySpectrumAngular
/-!
# The unrestricted circular occupation basis

Finite-support occupation strings form an orthonormal basis of the
incomplete tensor product. The totality argument varies one site at a
time, using the complete circular basis in the actual paired space.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Occupation

abbrev Pattern := ℕ →₀ (ℕ × ℕ)

theorem vacant_after {w : Pattern} {N : ℕ} (h : w.support ⊆ Finset.range N)
    (i : ℕ) (hi : N ≤ i) : w i = 0 :=
  Finsupp.notMem_support_iff.mp fun e => (not_lt.mpr hi) (Finset.mem_range.mp (h e))

def word (w : Pattern) : Word Position₂.h :=
  ⟨fun i => Circular.state (w i),by
    obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range w.support
    refine ⟨N,fun i hi => ?_⟩
    change Circular.state (w i) = _
    rw [vacant_after hN i hi]
    exact Circular.state_vacuum⟩

def vector (w : Pattern) : Sector := ket (word w)

theorem zero : vector 0 = vacuumKet := by
  exact congrArg ket (Subtype.ext (funext fun i => Circular.state_vacuum) :
    word 0 = reference Position₂.h)

theorem orthonormal : Orthonormal ℂ vector := by
  classical
  rw [orthonormal_iff_ite]
  intro w z
  by_cases h : w = z
  · subst z
    rw [if_pos rfl,vector,inner_ket _ _ (after_level (word w)) (after_level (word w))]
    refine Finset.prod_eq_one fun i _ => ?_
    change ⟪Circular.state (w i),Circular.state (w i)⟫_ℂ = 1
    rw [orthonormal_iff_ite.mp Circular.orthonormal,if_pos rfl]
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ z i := by
    by_contra! e
    exact h (Finsupp.ext e)
  let N := max (i+1) (max (level (word w)) (level (word z)))
  have hw : level (word w) ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hz : level (word z) ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  rw [vector,vector,inner_ket _ _ (N := N) (fun j hj => after_level _ _ (hw.trans hj))
    (fun j hj => after_level _ _ (hz.trans hj))]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr
    (Nat.lt_of_succ_le (le_max_left (i+1) _))) ?_
  change ⟪Circular.state (w i),Circular.state (z i)⟫_ℂ = 0
  rw [orthonormal_iff_ite.mp Circular.orthonormal,if_neg hi]

theorem induction {P : Sector → Prop} (x : Sector) (hc : IsClosed {y | P y})
    (hg : ∀ w, P (vector w)) (h0 : P 0)
    (ha : ∀ a b, P a → P b → P (a+b)) (hs : ∀ (c : ℂ) a, P a → P (c • a)) :
    P x := by
  have aux (n : ℕ) (f : Word Position₂.h)
      (ht : ∀ i ≥ n, ∃ z, f.val i = Circular.state z) : P (ket f) := by
    induction n generalizing f with
    | zero =>
      choose z hz using fun i => ht i (Nat.zero_le i)
      let w : Pattern := Finsupp.onFinset (Finset.range (level f))
        (fun i => if i < level f then z i else 0) (by
          intro i hi
          exact Finset.mem_range.mpr (by by_contra e; simp [e] at hi))
      have e : f = word w := by
        apply Subtype.ext
        funext i
        change f.val i = Circular.state (if i < level f then z i else 0)
        split_ifs with hi
        · exact hz i
        · rw [after_level f i (le_of_not_gt hi)]
          exact Circular.state_vacuum.symm
      rw [e]
      exact hg w
    | succ n ih =>
      have hx (v : H₂) : P (slot f n v) := by
        refine Circular.total.induction (fun y => P (slot f n y))
          (hc.preimage (slot f n).continuous) (by simpa only [map_zero] using h0)
          (fun a b p q => by dsimp only; rw [map_add]; exact ha _ _ p q)
          (fun c a p => by dsimp only; rw [map_smul]; exact hs _ _ p) ?_ v
        intro z
        rw [slot_apply]
        apply ih
        intro i hi
        rcases hi.eq_or_lt with h | h
        · subst i
          exact ⟨z,by simp [fill]⟩
        · simpa only [fill,if_neg h.ne'] using ht i h
      simpa only [slot_self] using hx (f.val n)
  exact Product.induction x hc (fun f => aux (level f) f
    (fun i hi => ⟨(0,0),by rw [after_level f i hi,Circular.state_vacuum]; rfl⟩)) h0 ha hs

theorem total : ⊤ ≤ (Submodule.span ℂ (Set.range vector)).topologicalClosure := by
  let K := (Submodule.span ℂ (Set.range vector)).topologicalClosure
  intro x _
  exact induction (P := fun x => x ∈ K) x (Submodule.isClosed_topologicalClosure _)
    (fun w => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w,rfl⟩))
    K.zero_mem (fun _ _ => K.add_mem) (fun c _ => K.smul_mem c)

def basis : HilbertBasis Pattern ℂ Sector := HilbertBasis.mk orthonormal total

theorem ext {x y : Sector} (e : ∀ w, ⟪vector w,x⟫_ℂ = ⟪vector w,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro z
  exact induction (P := fun a => ⟪a,x⟫_ℂ = ⟪a,y⟫_ℂ) z
    (isClosed_eq (by fun_prop) (by fun_prop)) e (by simp)
    (fun a b ha hb => by simp only [inner_add_left,ha,hb])
    (fun c a ha => by simp only [inner_smul_left,ha])

#print axioms orthonormal
#print axioms total
#print axioms ext
end Occupation
end ADM.Gowdy.Operator.Spectrum
