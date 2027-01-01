import Openlight

/- **Each single wave is a clock for the matter and all other waves.** The patterns of the whole field are split into the number of quanta in one wave `k₀` and the pattern of the other waves (`apart`). A solution of the equation without time for the whole field (`Still`) then gives a state of one wave and the rest of the world in the sense of `Anyrest.Rests` (`rests`). The rest of the world is the matter together with all other waves, and its law is the law of `Openlight`, in which they all act on each other. So `Anyrest.every_rest` applies (`every_wave`). -/
namespace Openclock
open scoped InnerProductSpace Topology
open ContinuousLinearMap MeasureTheory Filter Anyrest Openlaw Openpaths Stored Waveclocks Truecounts Atomlight Openfield Openlight Blocks Blockforce
open OneTime (turn turn_norm turn_add)

section join
variable {κ : Type*} {k₀ : κ}

variable (k₀) in
/-- The waves other than `k₀`. -/
abbrev Others := {k : κ // k ≠ k₀}

/-- The pattern with `n` quanta in the wave `k₀` and the quanta `m` in the other waves. -/
noncomputable def join (n : ℕ) (m : Others k₀ →₀ ℕ) : κ →₀ ℕ := m.embDomain (Function.Embedding.subtype _) + Finsupp.single k₀ n

theorem join_own (n : ℕ) (m : Others k₀ →₀ ℕ) : join n m k₀ = n := by
  rw [join, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.embDomain_notin_range, zero_add]
  rintro ⟨k, hk⟩
  exact k.2 hk

theorem join_other (n : ℕ) (m : Others k₀ →₀ ℕ) (k : Others k₀) : join n m k = m k := by
  rw [join, Finsupp.add_apply, Finsupp.single_eq_of_ne k.2, add_zero]
  exact Finsupp.embDomain_apply (Function.Embedding.subtype _) m k

/-- A pattern in all waves is a number of quanta in the wave `k₀` and a pattern in the other waves. -/
noncomputable def apart : ℕ × (Others k₀ →₀ ℕ) ≃ (κ →₀ ℕ) where
  toFun p := join p.1 p.2
  invFun q := (q k₀, q.subtypeDomain (· ≠ k₀))
  left_inv p := Prod.ext (join_own _ _) (Finsupp.ext fun k => join_other _ _ k)
  right_inv q := Finsupp.ext fun k => by
    by_cases h : k = k₀
    · subst h; exact join_own _ _
    · exact join_other _ _ ⟨k, h⟩

theorem same_join {n : ℕ} {m : Others k₀ →₀ ℕ} {q : κ →₀ ℕ} (own : q k₀ = n) (other : ∀ k : Others k₀, q k = m k) : q = join n m := Finsupp.ext fun k => by
  by_cases h : k = k₀
  · subst h; rw [own, join_own]
  · exact (other ⟨k, h⟩).trans (join_other n m ⟨k, h⟩).symm

theorem more_own (n : ℕ) (m : Others k₀ →₀ ℕ) : join n m + Finsupp.single k₀ 1 = join (n + 1) m :=
  same_join (by rw [Finsupp.add_apply, join_own, Finsupp.single_eq_same]) fun k => by rw [Finsupp.add_apply, join_other, Finsupp.single_eq_of_ne k.2, add_zero]

theorem less_own (n : ℕ) (m : Others k₀ →₀ ℕ) : join n m - Finsupp.single k₀ 1 = join (n - 1) m :=
  same_join (by rw [Finsupp.tsub_apply, join_own, Finsupp.single_eq_same]) fun k => by rw [Finsupp.tsub_apply, join_other, Finsupp.single_eq_of_ne k.2, tsub_zero]

theorem single_other (k l : Others k₀) : Finsupp.single (k : κ) 1 (l : κ) = Finsupp.single k 1 l := by
  classical
  simp only [Finsupp.single_apply, Subtype.ext_iff]

theorem more_other (n : ℕ) (m : Others k₀ →₀ ℕ) (k : Others k₀) : join n m + Finsupp.single (k : κ) 1 = join n (m + Finsupp.single k 1) :=
  same_join (by rw [Finsupp.add_apply, join_own, Finsupp.single_eq_of_ne k.2.symm, add_zero]) fun l => by rw [Finsupp.add_apply, join_other, single_other, Finsupp.add_apply]

theorem less_other (n : ℕ) (m : Others k₀ →₀ ℕ) (k : Others k₀) : join n m - Finsupp.single (k : κ) 1 = join n (m - Finsupp.single k 1) :=
  same_join (by rw [Finsupp.tsub_apply, join_own, Finsupp.single_eq_of_ne k.2.symm, tsub_zero]) fun l => by rw [Finsupp.tsub_apply, join_other, single_other, Finsupp.tsub_apply]

theorem energy_join (f : κ → ℝ) (n : ℕ) (m : Others k₀ →₀ ℕ) : energy f (join n m) = f k₀ * n + energy (fun k : Others k₀ => f k) m := by
  rw [join, energy_add, energy_one, add_comm, mul_comm]
  congr 1
  exact Finsupp.sum_embDomain

end join

variable {κ : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The equation without time for the whole field and the matter.** `Φ n` is the state of the matter that belongs to the pattern `n` of the quanta in all waves. The squares of the lengths add up to one. For every pattern the energy of the quanta, the energy of the matter and the energy between matter and all waves add up to `E`. The energy `h` of the matter appears through its law `R t = exp (- i h t)`: the condition says that `Φ n` is in the domain of `h` and that `energy f n Φ n + h Φ n + acts A Φ n = E Φ n`. -/
structure Still (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A : κ → W →L[ℂ] W) (E : ℝ) (Φ : (κ →₀ ℕ) → W) : Prop where
  one : HasSum (fun n => ‖Φ n‖ ^ 2) 1
  rule : ∀ n s, HasDerivAt (fun s => turn ((energy f n - E) * s) • (R s).symm (Φ n)) (-Complex.I • turn ((energy f n - E) * s) • (R s).symm (Openfield.acts A Φ n)) s

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ} {Φ : (κ →₀ ℕ) → W}

/-- The sum over all waves is the term of one wave and the sum over the others. -/
theorem acts_join (hA : Summable fun k => ‖A k‖ ^ 2) (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (k₀ : κ) (n : ℕ) (m : Others k₀ →₀ ℕ) :
    Openfield.acts A Φ (join n m) = ((√(n : ℝ) : ℂ) • A k₀ (Φ (join (n - 1) m)) + (√((n : ℝ) + 1) : ℂ) • adjoint (A k₀) (Φ (join (n + 1) m))) + Openfield.acts (fun k : Others k₀ => A k) (fun m => Φ (join n m)) m := by
  classical
  have s := (into_adds A Φ (join n m)).add (out_adds hA hΦ (join n m))
  have k := s.sum_add_tsum_subtype_compl {k₀}
  rw [Finset.sum_singleton] at k
  rw [Openfield.acts, ← k, join_own, more_own, less_own, Nat.cast_succ]
  congr 1
  let e : {k // k ∉ ({k₀} : Finset κ)} ≃ Others k₀ := Equiv.subtypeEquivRight fun k => by rw [Finset.mem_singleton]
  rw [Openfield.acts, ← e.tsum_eq]
  refine tsum_congr fun k => ?_
  have j : ((e k : Others k₀) : κ) = (k : κ) := rfl
  rw [← join_other n m (e k), ← less_other, ← more_other, j]

variable [Countable κ]

omit [InnerProductSpace ℂ W] [CompleteSpace W] [Countable κ] in
theorem part_adds (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (k₀ : κ) (n : ℕ) : Summable fun m : Others k₀ →₀ ℕ => ‖Φ (join n m)‖ ^ 2 :=
  hΦ.comp_injective fun m m' h => (Prod.ext_iff.mp (apart.injective (a₁ := (n, m)) (a₂ := (n, m')) h)).2

/-- The state of the matter and all other waves that belongs to `n` quanta in the wave `k₀`. -/
noncomputable def rest (Φ : (κ →₀ ℕ) → W) (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (k₀ : κ) (n : ℕ) : Field (Others k₀) W := pack (fun m => Φ (join n m)) (part_adds hΦ k₀ n)

omit [CompleteSpace W] in
/-- Sums over all patterns can be taken wave by wave. -/
theorem rest_sum (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (k₀ : κ) (c : ℕ → ℝ) {T : ℝ} (h : HasSum (fun n : κ →₀ ℕ => c (n k₀) * ‖Φ n‖ ^ 2) T) : HasSum (fun n => c n * ‖rest Φ hΦ k₀ n‖ ^ 2) T := by
  have k := (apart (k₀ := k₀)).hasSum_iff.mpr h
  refine k.prod_fiberwise fun n => ?_
  have e : ((fun n : κ →₀ ℕ => c (n k₀) * ‖Φ n‖ ^ 2) ∘ (apart (k₀ := k₀))) ∘ (fun m => (n, m)) = fun m => c n * ‖rest Φ hΦ k₀ n m‖ ^ 2 := funext fun m => by
    show c (join n m k₀) * ‖Φ (join n m)‖ ^ 2 = _
    rw [join_own, rest, pack_at]
  have s := (Cutlight.size_sum (rest Φ hΦ k₀ n)).mul_left (c n)
  rw [← e] at s
  exact s

/-- **The whole field gives one wave and the rest of the world.** -/
theorem rests (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) (st : Still f R A E Φ) (k₀ : κ) {M : ℝ → Field (Others k₀) W ≃ₗᵢ[ℂ] Field (Others k₀) W} (hM : Moves (fun k : Others k₀ => f k) R (fun k : Others k₀ => A k) M) :
    Rests (f k₀) M (beside (A k₀)) E (rest Φ st.one.summable k₀) where
  one := by
    have := rest_sum st.one.summable k₀ (fun _ => 1) (T := 1) (by simpa only [one_mul] using st.one)
    simpa only [one_mul] using this
  rule n s := by
    refine from_patterns law_ (hA.comp_injective Subtype.val_injective) hM (fun m t => ?_) s
    have r := st.rule (join n m) t
    have e : ∀ n, (rest Φ st.one.summable k₀ n : (Others k₀ →₀ ℕ) → W) = fun m => Φ (join n m) := fun n => funext fun m => pack_at _ m
    have q : energy f (join n m) - E = energy (fun k : Others k₀ => f k) m + (f k₀ * n - E) := by rw [energy_join]; ring
    have a : Openfield.acts A Φ (join n m) = Openfield.acts (fun k : Others k₀ => A k) (rest Φ st.one.summable k₀ n) m + Blockforce.acts (beside (A k₀)) (rest Φ st.one.summable k₀) n m := by
      rw [acts_join hA st.one.summable k₀, e, add_comm, Blockforce.acts, at_add, at_smul, at_smul, beside_star, beside_at, beside_at, e, e]
    rw [q, a] at r
    rw [e] at r ⊢
    exact r

/-- **Each wave of a field with infinitely many waves is a clock for the matter and all other waves.** The matter is anything, with any law `R`; its energy need not have a bound. There are at most countably many waves. Each wave `k` exchanges single quanta with the matter through its own quantity `A k`, with the true strength, which has no bound. The sum of the squares of the `‖A k‖` is finite. The whole is in any state `Φ` with one exact energy `E`, so it never changes.

Choose any wave `k₀` with a positive frequency and a finite mean `T` of its number of quanta and one more, and any number `L` of marks. Let `M` be the law of the matter and all other waves that act on each other. Then the numbers of quanta of the wave `k₀` can be cut into blocks. For each block there is one solution `ψ i` of Schrödinger's equation, for the matter and all other waves together, in the classical wave that belongs to the block. The state in which the mark `b` leaves the matter and the other waves is `ψ i` at the time of this mark, up to the turning of its phase. The squares of all errors add up to at most `4 (2 π / f k₀) ^ 2 ‖A k₀‖ ^ 2 (L + 2 T / L)`. The chances of all answers add up to one. -/
theorem every_wave (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) (st : Still f R A E Φ) {k₀ : κ} (f0 : 0 < f k₀) {T : ℝ} (mean : HasSum (fun n : κ →₀ ℕ => ((n k₀ : ℝ) + 1) * ‖Φ n‖ ^ 2) T) {L : ℕ} (L0 : 0 < L)
    {M : ℝ → Field (Others k₀) W ≃ₗᵢ[ℂ] Field (Others k₀) W} (hM : Moves (fun k : Others k₀ => f k) R (fun k : Others k₀ => A k) M) {φ : ℕ → Field (Others k₀) W} (hφ : φ = rest Φ st.one.summable k₀) :
    ∃ s, 0 < s ∧ s ≤ L ∧ ∃ ψ : ℕ → ℝ → Field (Others k₀) W,
      (∀ i, ψ i 0 = left (start s L i) (size s L i) φ 0 ∧ (∀ t, ‖ψ i t‖ = ‖ψ i 0‖) ∧ Runs (f k₀) M (beside (A k₀)) (start s L i) (ψ i)) ∧
      (∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖turn (-E * moment (f k₀) (size s L i) b) • left (start s L i) (size s L i) φ b - ψ i (moment (f k₀) (size s L i) b)‖ ^ 2 ≤ 4 * (2 * Real.pi / f k₀) ^ 2 * ‖A k₀‖ ^ 2 * (L + 2 * T / L)) ∧
      Tendsto (fun I => ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖left (start s L i) (size s L i) φ b‖ ^ 2) atTop (𝓝 1) := by
  have r : Rests (f k₀) M (beside (A k₀)) E φ := by rw [hφ]; exact rests law_ hA st k₀ hM
  have m : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) T := by rw [hφ]; exact rest_sum st.one.summable k₀ (fun n => (n : ℝ) + 1) mean
  have T0 : 0 ≤ T := m.nonneg fun n => by positivity
  obtain ⟨s, s0, sL, ψ, sol, near⟩ := every_rest f0 hM.goes r m L0
  refine ⟨s, s0, sL, ψ, sol, fun I => (near I).trans ?_, all_answers r s0 L0⟩
  have b : ‖beside (κ := Others k₀) (A k₀)‖ ≤ ‖A k₀‖ := norm_compLpL_le _
  gcongr

#print axioms join_own
#print axioms join_other
#print axioms same_join
#print axioms more_own
#print axioms less_own
#print axioms single_other
#print axioms more_other
#print axioms less_other
#print axioms energy_join
#print axioms acts_join
#print axioms part_adds
#print axioms rest_sum
#print axioms rests
#print axioms every_wave
end Openclock
