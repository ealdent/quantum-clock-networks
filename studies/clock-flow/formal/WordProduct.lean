import ClockFlow.CostSupport

/-! Even coherent intermediate states cannot bypass the order by
interference. The change of basis is proved complete in both directions. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
open scoped ComplexConjugate
variable {n : ℕ}

theorem word_resolution (i j : Fin (2^n)) :
    ∑ s : Register n, word s i * conj (word s j) = if i=j then (2:ℂ)^n else 0 := by
  have b (k : Fin n) : ∑ x, signMatrix (bits n i k) x * conj (signMatrix (bits n j k) x) =
      if bits n i k = bits n j k then 2 else 0 := by
    cases bits n i k <;> cases bits n j k <;> norm_num [signMatrix]
  have g := Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun k x => signMatrix (bits n i k) x * conj (signMatrix (bits n j k) x))
  simp only [b] at g
  simp only [word,map_prod,← prod_mul_distrib]
  rw [← g]
  by_cases e : i=j
  · simp [e]
  obtain ⟨k,h⟩ : ∃ k, bits n i k≠bits n j k := by
    by_contra! w; exact e ((bits n).injective (funext w))
  rw [if_neg e]
  exact prod_eq_zero (mem_univ k) (if_neg h)

def overlap (s : Register n) (v : Fin (2^n) → ℂ) :=
  (fun i => conj (word s i)) ⬝ᵥ v

theorem resolution (v : Fin (2^n) → ℂ) :
    (∑ s : Register n, overlap s v • word s) = (2:ℂ)^n • v := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,overlap,dotProduct,sum_mul]
  rw [sum_comm]
  have m (j : Fin (2^n)) (s : Register n) :
      conj (word s j)*v j*word s i=word s i*conj (word s j)*v j := by ring
  simp only [m,← sum_mul,word_resolution,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

theorem insert_words (U V : Op (2^n)) (t s : Register n) :
    ∑ r : Register n, entry V r s * entry U t r = (2:ℂ)^n * entry (U*V) t s := by
  have h := congrArg (fun v => overlap t (U *ᵥ v)) (resolution (V *ᵥ word s))
  simp only [mulVec_sum,mulVec_smul,overlap,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,mulVec_mulVec] at h
  exact h

def Respects (U : Op (2^n)) :=
  ∀ t s : Register n, entry U t s ≠ 0 → Keeps s t

theorem respects_mul {U V : Op (2^n)} (h : Respects U) (g : Respects V) :
    Respects (U*V) := by
  intro t s ne
  by_contra bad
  have z : ∑ r : Register n, entry V r s * entry U t r = 0 := by
    apply sum_eq_zero
    intro r _
    by_cases e : entry V r s = 0
    · rw [e,zero_mul]
    by_cases f : entry U t r = 0
    · rw [f,mul_zero]
    exact (bad (fun k a => h t r f k (g r s e k a))).elim
  rw [insert_words] at z
  exact mul_ne_zero (pow_ne_zero n (by norm_num : (2:ℂ)≠0)) ne z

theorem respects_one (n : ℕ) : Respects (1 : Op (2^n)) := by
  intro t s h
  rw [entry,one_mulVec,word_dual] at h
  split_ifs at h with e
  · subst t
    exact fun _ v => v
  contradiction

theorem respects_add {U V : Op (2^n)} (h : Respects U) (g : Respects V) :
    Respects (U+V) := by
  intro t s ne
  by_contra bad
  have x : entry U t s=0 := by by_contra z; exact bad (h _ _ z)
  have y : entry V t s=0 := by by_contra z; exact bad (g _ _ z)
  simp only [entry,add_mulVec,Pi.add_apply,mul_add,sum_add_distrib] at ne x y
  exact ne (by rw [x,y,add_zero])

end ClockFlow.Rungs
