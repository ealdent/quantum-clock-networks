import TorusSharpJointBasis

/-! # A simultaneous approximation in all ten graph norms -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {h : ℝ} {i k : Fin 5} {x y q p : ↥neutral}

private theorem weak_joint (hh : h ≠ 0) (hq : (x,q) ∈ graph (Q i))
    (hp : (x,p) ∈ graph (P h i)) (μ : Occ) :
    let d := (-Complex.I * (h:ℂ))⁻¹ • p
    ⟪j (e μ),q + (1/2:ℂ) • d⟫_ℂ = ⟪j (raise i (e μ)),x⟫_ℂ ∧
    ⟪j (e μ),q - (1/2:ℂ) • d⟫_ℂ = ⟪j (lower i (e μ)),x⟫_ℂ := by
  have hc : -Complex.I * (h:ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh)
  have he := graph_weak (Q_sym i) hq (e μ)
  have hd := graph_weak (P_sym h i) hp (e μ)
  rw [Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,
      inner_smul_left,inner_add_left,map_div₀,map_one,map_ofNat] at he
  rw [P,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,
      inner_smul_left,inner_sub_left,map_mul,map_neg,Complex.conj_I,
      Complex.conj_ofReal,neg_mul (-Complex.I),neg_mul (-Complex.I * (h:ℂ))] at hd
  dsimp only
  rw [inner_add_right,inner_sub_right,inner_smul_right,inner_smul_right,← he,← hd,
    mul_neg,inv_mul_cancel_left₀ hc]
  constructor <;> ring

/-- Plain finite occupation truncation already gives graph convergence
in both directions when their graph values exist simultaneously. -/
theorem finitePart_pair (hh : h ≠ 0) (hq : (x,q) ∈ graph (Q i))
    (hp : (x,p) ∈ graph (P h i)) :
    Tendsto (fun s => j (Q i (finitePart x s))) atTop (𝓝 q) ∧
    Tendsto (fun s => j (P h i (finitePart x s))) atTop (𝓝 p) := by
  let c := -Complex.I * (h:ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh)
  let d := c⁻¹ • p
  have hl := finitePart_lower (x := x) (y := q + (1/2:ℂ) • d) i
    (fun μ => (weak_joint hh hq hp μ).1)
  have hr := finitePart_raise (x := x) (y := q - (1/2:ℂ) • d) i
    (fun μ => (weak_joint hh hq hp μ).2)
  constructor
  · have he : (1/2:ℂ) • ((q + (1/2:ℂ) • d) + (q - (1/2:ℂ) • d)) = q := by module
    simpa only [Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,he]
      using (hl.add hr).const_smul (1/2:ℂ)
  · have he : c • ((q + (1/2:ℂ) • d) - (q - (1/2:ℂ) • d)) = p := by
      rw [show (q + (1/2:ℂ) • d) - (q - (1/2:ℂ) • d) = d by module]
      exact smul_inv_smul₀ hc p
    simpa only [P,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,he]
      using (hl.sub hr).const_smul c

/-- One fixed exhaustion works simultaneously for all vectors, all five
positions and momenta and every nonzero choice of momentum units.
For each slot the two graph memberships are only needed at that slot. -/
theorem joint_core : ∃ s : ℕ → Finset Occ, Tendsto s atTop atTop ∧
    ∀ x : ↥neutral, Tendsto (fun n => j (finitePart x (s n))) atTop (𝓝 x) ∧
    ∀ (h : ℝ) (i : Fin 5) (q p : ↥neutral), h ≠ 0 →
      (x,q) ∈ graph (Q i) → (x,p) ∈ graph (P h i) →
      Tendsto (fun n => j (Q i (finitePart x (s n)))) atTop (𝓝 q) ∧
      Tendsto (fun n => j (P h i (finitePart x (s n)))) atTop (𝓝 p) := by
  obtain ⟨s,hs⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset Occ))
  refine ⟨s,hs,fun x => ⟨(finitePart_limit x).comp hs,?_⟩⟩
  intro h i q p hh hq hp
  obtain ⟨hq',hp'⟩ := finitePart_pair hh hq hp
  exact ⟨hq'.comp hs,hp'.comp hs⟩

#print axioms finitePart_pair
#print axioms joint_core

end ADM.Quantum.Sharp.Free
