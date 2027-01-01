import JetWardLimitSpine

/-! # Finite lists of Ward and locality tests -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {d k : ℕ}

theorem spine_one (A : Scheme E) : spine A 1 = fun n => (A n).two := by
  funext n
  apply MultilinearMap.ext
  intro f
  rfl

theorem seed_chain (hd : DisjointDepth A (2*k)) (hk : 1 ≤ k)
    (hb : Caps (spine A k)) (hr : Lower (spine A k)) (hs : Spatial (spine A k))
    (xs : List R) (he : xs.length = k) (z : R) : Fades (state A (chain A xs z)) := by
  subst k
  rcases eq_or_lt_of_le hk with hl|hl
  · have h₀ : WeakAt A 2 0 := by
      intro f g hfg v w hv hw
      exact hd f g hfg v w (by omega) (by omega)
    rw [← hl,spine_one] at hb hr hs
    obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp hl.symm
    exact binary h₀ hb hr hs f z
  · have hcard : 3 ≤ Fintype.card (Fin (xs.length+1)) := by rw [Fintype.card_fin]; omega
    have h := tree _ hcard hb (hr.equibounded hb).growth hd.localizes hs
      (Fin.snoc (α:=fun _ => R) xs.get z)
    simpa only [spine_apply,index_at] using h

/-- d is the length of the word on which the HH bracket is to be tested.
The inputs concern only the right-nested chains on the seed, and only
matrix elements at even total outside lengths 2 through 2d+2. -/
structure Controlled (A : Scheme E) (d : ℕ) : Prop where
  outside : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → DisjointDepth A (2*k)
  cap : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → Caps (spine A k)
  lower : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → Lower (spine A k)
  spatial : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → Spatial (spine A k)

def Vanishing (A : Scheme E) (d : ℕ) : Prop :=
  ∀ xs : List R, 1 ≤ xs.length → xs.length ≤ d+1 → ∀ z, Fades (state A (chain A xs z))

theorem Controlled.vanish (hc : Controlled A d) : Vanishing A d := by
  intro xs hl hu z
  exact seed_chain (hc.outside _ hl hu) hl (hc.cap _ hl hu) (hc.lower _ hl hu)
    (hc.spatial _ hl hu) xs rfl z

theorem controlled (ho : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → DisjointDepth A (2*k))
    (hc : ∀ j : ℕ, 2 ≤ j → j ≤ d+2 → WordCap A j)
    (hr : Smeared A) (hs : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → Spatial (spine A k)) :
    Controlled A d :=
  ⟨ho,fun k _ _ => cap_spine (hc (k+1) (by omega) (by omega)),
    fun k _ _ => (hr.spine_regular k).lower,hs⟩

theorem Represented.control (hr : Represented A)
    (ho : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → DisjointDepth A (2*k))
    (hc : ∀ j : ℕ, 2 ≤ j → j ≤ d+2 → WordCap A j) : Controlled A d :=
  controlled ho hc hr.smeared fun k _ _ => hr.covariant.spine_spatial k

#print axioms seed_chain
#print axioms Controlled.vanish
#print axioms Represented.control
end ADM.Quantum.JetWard.Regulated
