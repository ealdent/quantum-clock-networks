import TorusSharpFree

/-! # Growth in the highest occupied shear slot -/
noncomputable section
namespace ADM.Quantum.Sharp.Free.Cone
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- A highest coefficient in one chosen shear direction. All other slots are arbitrary. -/
structure Top (i : Fin 5) (x : D) (μ : Occ) : Prop where
  live : x μ ≠ 0
  above : ∀ ν : Occ, num i μ < num i ν → x ν = 0

theorem has_top (i : Fin 5) {x : D} (hx : x ≠ 0) : ∃ μ, Top i x μ := by
  obtain ⟨μ,hμ,hmax⟩ := Finset.exists_max_image x.support (num i)
    (Finsupp.support_nonempty_iff.mpr hx)
  refine ⟨μ,Finsupp.mem_support_iff.mp hμ,?_⟩
  intro ν hn
  by_contra he
  exact hn.not_ge (hmax ν (Finsupp.mem_support_iff.mpr he))

theorem coeff (i : Fin 5) (x : D) (μ : Occ) :
    Q i x μ = (1/2:ℂ) * (amp (num i μ) * x (down i μ) +
      amp (num i μ + 1) * x (up i μ)) := by
  rw [← inner_e_j,← Q_sym i (e μ) x]
  simp only [Q,LinearMap.smul_apply,LinearMap.add_apply,lower_e,raise_e,map_smul,map_add,
    inner_smul_left,inner_add_left,inner_e_j,conj_amp,map_div₀,map_one,map_ofNat]

variable {i : Fin 5} {x : D} {μ : Occ}

theorem Top.next_eq (h : Top i x μ) :
    Q i x (up i μ) = (1/2:ℂ) * (amp (num i μ + 1) * x μ) := by
  rw [coeff,num_up,down_up,h.above (up i (up i μ)) (by rw [num_up,num_up]; omega),
    mul_zero,add_zero]

theorem Top.next_sq (h : Top i x μ) :
    ‖Q i x (up i μ)‖ ^ 2 = ((num i μ : ℝ) + 1)/4 * ‖x μ‖ ^ 2 := by
  rw [h.next_eq,norm_mul,norm_mul,mul_pow,mul_pow,norm_div,norm_one,Complex.norm_ofNat,
    amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),Nat.cast_add,
    Nat.cast_one]
  ring

theorem Top.next (h : Top i x μ) : Top i (Q i x) (up i μ) := by
  constructor
  · rw [h.next_eq]
    exact mul_ne_zero (by norm_num) (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') h.live)
  · intro ν hn
    rw [num_up] at hn
    rw [coeff,h.above (down i ν) (by rw [num_down]; omega),
      h.above (up i ν) (by rw [num_up]; omega),mul_zero,mul_zero,add_zero,mul_zero]

theorem coeff_le (x : D) (μ : Occ) : ‖x μ‖ ≤ ‖j x‖ := by
  rw [← inner_e_j]
  simpa only [j_e_unit,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (j (e μ)) (j x)

#print axioms has_top
#print axioms Top.next_sq
#print axioms Top.next

end ADM.Quantum.Sharp.Free.Cone
