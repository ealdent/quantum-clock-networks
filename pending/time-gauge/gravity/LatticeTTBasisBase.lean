import LatticeTTPolarizations

/-! # A pair of real polarization tensors at each integer wavevector

The sign of the wavevector does not change the chosen pair. A single
choice is made on each pair of antipodal points, with no assertion of
continuity of that choice under changes of direction. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

private def lead (p : Lattice) : ℤ :=
  if p 0 ≠ 0 then p 0 else if p 1 ≠ 0 then p 1 else p 2

private theorem lead_zero {p : Lattice} (h : lead p = 0) : p = 0 := by
  unfold lead at h
  split at h
  · contradiction
  split at h
  · contradiction
  funext i
  fin_cases i <;> simp_all

private def canonical (p : Lattice) := if lead p < 0 then -p else p

private theorem canonical_neg (p : Lattice) : canonical (-p) = canonical p := by
  have e : lead (-p) = -lead p := by
    simp [lead,apply_ite Neg.neg]
  rw [canonical,canonical,e,neg_neg]
  rcases lt_trichotomy (lead p) 0 with h|h|h
  · rw [if_pos h,if_neg (by omega)]
  · rw [lead_zero h,neg_zero]
    simp
  · rw [if_neg (not_lt.mpr h.le),if_pos (by omega)]

private theorem canonical_ne {p : Lattice} (hp : p ≠ 0) : canonical p ≠ 0 := by
  unfold canonical
  split <;> simp [hp]

private theorem available (p : Lattice) :
    ∃ u : Fin 2 → Tensor ℝ, p ≠ 0 →
      (∀ i, TT p (u i)) ∧ (∀ i j, pair (u i) (u j) = if i = j then 2 else 0) := by
  by_cases hp : p = 0
  · exact ⟨0,fun h => (h hp).elim⟩
  obtain ⟨A,B,hA,hB,a,b,ho⟩ := exists_pair hp
  refine ⟨![A,B],fun _ => ⟨?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
  · intro i j
    have he := (pair_comm B A).trans ho
    fin_cases i <;> fin_cases j <;> simp [a,b,ho,he]

def pol (p : Lattice) (i : Fin 2) : Tensor ℝ := (available (canonical p)).choose i

theorem pol_neg (p : Lattice) (i : Fin 2) : pol (-p) i = pol p i := by
  exact congrArg (fun q => (available q).choose i) (canonical_neg p)

variable {p : Lattice}

theorem TT.reverse {A : Tensor ℝ} (h : TT p A) : TT (-p) A := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,h.2.2,neg_zero]

theorem pol_tt (hp : p ≠ 0) (i : Fin 2) : TT p (pol p i) := by
  have h : TT (canonical p) (pol p i) :=
    ((available _).choose_spec (canonical_ne hp)).1 i
  by_cases e : lead p < 0
  · rw [show canonical p = -p from if_pos e] at h
    simpa only [neg_neg] using h.reverse
  · rwa [show canonical p = p from if_neg e] at h

theorem pol_pair (hp : p ≠ 0) (i j : Fin 2) :
    pair (pol p i) (pol p j) = if i = j then 2 else 0 :=
  ((available _).choose_spec (canonical_ne hp)).2 i j

theorem pol_norm (hp : p ≠ 0) (i : Fin 2) : pair (pol p i) (pol p i) = 2 := by
  rw [pol_pair hp,if_pos rfl]

#print axioms pol_tt
#print axioms pol_pair
#print axioms pol_neg
end ADM.Quantum.LatticeTT
