import TorusSharpDomainGraph
import TorusSharpDomainChain

/-! # Essential self-adjointness of position and momentum on the neutral core

Each chain keeps every other occupation fixed. Bessel's inequality on that
chain supplies the square summability required by the deficiency argument.
-/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open AntiWick.Infinite (momentum)

/-- Erasing only the distinguished mode gives an origin for each number state. -/
private theorem chain_origin (i : Fin 5) (μ : Occ) :
    ∃ ν : Occ, num i ν = 0 ∧ (up i)^[num i μ] ν = μ := by
  generalize he : num i μ = n
  induction n generalizing μ with
  | zero => exact ⟨μ,he,rfl⟩
  | succ n ih =>
    have hm : mode i ∈ μ.val := by
      by_contra hn
      rw [num_zero hn] at he
      contradiction
    obtain ⟨ν,hν,hn⟩ := ih (down i μ) (by rw [num_down,he,Nat.succ_sub_one])
    exact ⟨ν,hν,by rw [Function.iterate_succ_apply',hn,up_down _ _ hm]⟩

private theorem chain_zero {i : Fin 5} {ν : Occ} (hν : num i ν = 0)
    {x : ↥neutral} {z c : ℂ} (hz : z.im ≠ 0)
    (hr : ∀ μ : Occ, conj c * amp (num i μ) * ⟪j (e (down i μ)),x⟫_ℂ +
      c * amp (num i μ + 1) * ⟪j (e (up i μ)),x⟫_ℂ = z * ⟪j (e μ),x⟫_ℂ) :
    ∀ n : ℕ, ⟪j (e ((up i)^[n] ν)),x⟫_ℂ = 0 := by
  let g (n : ℕ) := (up i)^[n] ν
  have hsucc (n : ℕ) : g (n+1) = up i (g n) := Function.iterate_succ_apply' _ _ _
  have hdown (n : ℕ) : down i (g (n+1)) = g n := by rw [hsucc,down_up]
  have hnum (n : ℕ) : num i (g n) = n := by
    induction n with
    | zero => exact hν
    | succ n ih => rw [hsucc,num_up,ih]
  have hi : Function.Injective g := Function.LeftInverse.injective hnum
  have ho : Orthonormal ℂ (fun n => j (e (g n))) := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [inner_e]
    simp only [hi.eq_iff]
  refine jacobi_no_defect hz (a := fun n => c * amp (n+1)) (C := ‖c‖)
    ?_ (ho.inner_products_summable x) ?_ ?_
  · intro n
    rw [norm_mul,amp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.sqrt_le_left (by positivity)).mpr
      (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by decide))
  · have h := hr (g 0)
    rw [hnum,amp_zero,mul_zero,zero_mul,zero_add,← hsucc] at h
    exact h
  · intro n
    have h := hr (g (n+1))
    rw [hnum,hdown,← hsucc] at h
    rw [map_mul,conj_amp]
    exact h

/-- Every Hermitian one-mode combination of the two ladder operators has
trivial deficiency spaces on the full physical sector. -/
theorem maximal_of_ladder {A : Op D} (hs : NormalField.Sym j A) (i : Fin 5) (c : ℂ)
    (ha : A = c • lower i + conj c • raise i) : Maximal A := by
  apply maximal_of_no_defect hs
  intro z hz x hw
  have hr (μ : Occ) : conj c * amp (num i μ) * ⟪j (e (down i μ)),x⟫_ℂ +
      c * amp (num i μ + 1) * ⟪j (e (up i μ)),x⟫_ℂ = z * ⟪j (e μ),x⟫_ℂ := by
    rw [← hw (e μ),ha]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,lower_e,raise_e,map_add,map_smul,
      inner_add_left,inner_smul_left,starRingEnd_self_apply,conj_amp,mul_assoc]
  have he (μ : Occ) : ⟪j (e μ),x⟫_ℂ = 0 := by
    obtain ⟨ν,hν,he⟩ := chain_origin i μ
    have h := chain_zero hν hz hr (num i μ)
    rwa [he] at h
  apply Subtype.ext
  apply lp.ext
  funext μ
  change x.val μ = 0
  by_cases h : momentum μ = 0
  · have hk := he ⟨μ,h⟩
    rw [j_e] at hk
    exact (AntiWick.basis_left μ x.val).symm.trans hk
  · exact x.property μ h

theorem Q_maximal (i : Fin 5) : Maximal (Q i) := by
  apply maximal_of_ladder (Q_sym i) i (1/2)
  rw [Q,smul_add,map_div₀,map_one,map_ofNat]

theorem P_maximal (h : ℝ) (i : Fin 5) : Maximal (P h i) := by
  apply maximal_of_ladder (P_sym h i) i (-Complex.I * (h : ℂ))
  apply LinearMap.ext
  intro x
  simp only [P,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,map_mul,
    map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal,smul_sub,neg_mul,neg_smul,
    sub_neg_eq_add]

#print axioms maximal_of_ladder
#print axioms Q_maximal
#print axioms P_maximal

end ADM.Quantum.Sharp.Free
