import GowdyBinary

/-! # Consistency of finite binary records

Commutation lets one append an extra output after the original ones.
Summing out any suffix leaves the entire law of the earlier bits unchanged.
The comparison estimate needs neither commutation nor normalized states. -/

noncomputable section
namespace ADM.Gowdy.Binary
open Filter
open scoped Topology
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {U : ℕ → H ≃ₗᵢ[ℂ] H}

theorem branch_port (h : ∀ i j x, U i (U j x) = U j (U i x))
    (n : ℕ) (e : Fin n → Bool) (i : ℕ) (b : Bool) (x : H) :
    branch U n e (port (U i) b x) = port (U i) b (branch U n e x) := by
  have he : U i (branch U n e x) = branch U n e (U i x) :=
    branch_intertwine (U := U) (V := U) (U i).toLinearIsometry (h i) n e x
  rw [port_apply, port_apply, ContinuousLinearMap.map_smul_of_tower, map_add,
    ContinuousLinearMap.map_smul_of_tower, he]

/-- Resolving the last bit and adding its two probabilities gives the
probability of the shorter record exactly. -/
theorem split (h : ∀ i j x, U i (U j x) = U j (U i x))
    (x : H) (n : ℕ) (e : Fin n → Bool) :
    (joint U (n+1)).born x (append false e) + (joint U (n+1)).born x (append true e) =
      (joint U n).born x e := by
  have hu := port_unit (U n) (branch U n e x)
  rw [Fintype.sum_bool, add_comm] at hu
  simpa only [Single.Instrument.born, joint, branch_append, branch_port h] using hu

theorem append_castLE {n N : ℕ} (hn : n ≤ N) (b : Bool) (e : Fin N → Bool) :
    append b e ∘ Fin.castLE (Nat.le_succ_of_le hn) = e ∘ Fin.castLE hn := by
  funext i
  change append b e (Fin.castLE hn i).castSucc = e (Fin.castLE hn i)
  rw [append, Fin.snoc_castSucc]

/-- Identical expectations for every real statistic of the first n bits. -/
theorem prefix_sum (h : ∀ i j x, U i (U j x) = U j (U i x))
    (x : H) {n N : ℕ} (hn : n ≤ N) (f : (Fin n → Bool) → ℝ) :
    (∑ e, f (e ∘ Fin.castLE hn) * (joint U N).born x e) =
      ∑ e, f e * (joint U n).born x e := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_append N, Finset.sum_comm]
    refine Eq.trans ?_ ih
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Fintype.sum_bool, append_castLE hN, append_castLE hN, ← mul_add,
      add_comm ((joint U (N+1)).born x (append true e)), split h]

/-- Exact marginalization for any event specified on the shorter tape. -/
theorem prefix_mass (h : ∀ i j x, U i (U j x) = U j (U i x))
    (x : H) {n N : ℕ} (hn : n ≤ N) (S : Finset (Fin n → Bool)) :
    (joint U N).mass x (Finset.univ.filter fun e => e ∘ Fin.castLE hn ∈ S) =
      (joint U n).mass x S := by
  have he := prefix_sum h x hn (fun e => if e ∈ S then 1 else 0)
  simpa only [Single.Instrument.mass, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using he

/-- The point probabilities of every shorter record are consistent. -/
theorem prefix_born (h : ∀ i j x, U i (U j x) = U j (U i x))
    (x : H) {n N : ℕ} (hn : n ≤ N) (e : Fin n → Bool) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin N → Bool => w ∘ Fin.castLE hn = e),
      (joint U N).born x w) = (joint U n).born x e := by
  simpa only [Single.Instrument.mass, Finset.mem_singleton, Finset.sum_singleton]
    using prefix_mass h x hn {e}

theorem instrument_compare {A : Type} [Fintype A] (B : Single.Instrument A H)
    (x y : H) (S : Finset A) :
    B.mass x S ≤ 2 * B.mass y S + 2 * ‖x-y‖^2 := by
  have he (e : A) : B.born x e ≤ 2 * B.born y e + 2 * B.born (x-y) e := by
    have hp := parallelogram_law_with_norm ℂ (B.branch e y) (B.branch e (x-y))
    rw [← map_add, show y + (x-y) = x by abel] at hp
    simp only [← sq, mul_add] at hp
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hp.le
  have hs := Finset.sum_le_sum (s := S) (fun e _ => he e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hu : B.mass (x-y) S ≤ ‖x-y‖^2 := by
    rw [← B.unit (x-y)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem mass_compare (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (x y : H)
    (S : Finset (Fin N → Bool)) :
    (joint U N).mass x S ≤ 2 * (joint U N).mass y S + 2 * ‖x-y‖^2 :=
  instrument_compare (joint U N) x y S

#print axioms branch_port
#print axioms split
#print axioms append_castLE
#print axioms prefix_sum
#print axioms prefix_mass
#print axioms prefix_born
#print axioms instrument_compare
#print axioms mass_compare

end ADM.Gowdy.Binary
