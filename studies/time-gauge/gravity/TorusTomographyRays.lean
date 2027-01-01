import TorusRead

/-! # Detecting both instantaneous motion and projective nonreturn -/
noncomputable section
namespace ADM.Quantum.TorusTomography
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open TorusRead (read)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

/-- A scalar propagator represents a physically undetectable return. -/
def NoReturn (A : Path E) (κ : ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, ∀ t ∈ I, r < t → ¬∃ z : ℂ, ∀ x : E, A.U κ r t x = z • x

def Active (A : Path E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ p q : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p,q⟫_ℂ = 0 ∧ ⟪p,A.H t q⟫_ℂ ≠ 0

def unit (x : E) : E := (‖x‖ : ℂ)⁻¹ • x

omit [CompleteSpace E] in
theorem unit_norm {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [CompleteSpace E] in
theorem unit_scale (x : E) : (‖x‖ : ℂ) • unit x = x := by
  by_cases h : x = 0
  · simp [h]
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)) _

omit [CompleteSpace E] in
/-- An operator that fixes every ray is scalar, including on an infinite-dimensional space. -/
theorem scalar (T : E →L[ℂ] E) (h : ∀ x : E, ‖x‖ = 1 → ∃ z : ℂ, T x = z • x) :
    ∃ z : ℂ, ∀ x : E, T x = z • x := by
  have hx (x : E) : ∃ z : ℂ, T x = z • x := by
    by_cases h0 : x = 0
    · exact ⟨0,by simp [h0]⟩
    obtain ⟨z,hz⟩ := h (unit x) (unit_norm h0)
    refine ⟨z,?_⟩
    calc
      T x = T ((‖x‖ : ℂ) • unit x) := by rw [unit_scale]
      _ = z • x := by rw [map_smul,hz,smul_comm,unit_scale]
  by_cases hn : ∃ p : E, ‖p‖ = 1
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨a,ha⟩ := h p hp
    have hpp : ⟪p,p⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hp]; simp
    have orth (y : E) (hy : ⟪p,y⟫_ℂ = 0) : T y = a • y := by
      obtain ⟨b,hb⟩ := hx y
      obtain ⟨c,hc⟩ := hx (p+y)
      rw [map_add,ha] at hc
      have e := congrArg (fun w => ⟪p,w⟫_ℂ) hc
      simp only [hb,inner_add_right,inner_smul_right,hpp,hy,mul_one,mul_zero,add_zero] at e
      rw [← e,smul_add] at hc
      exact add_left_cancel hc
    refine ⟨a,fun x => ?_⟩
    have e := orth (x - ⟪p,x⟫_ℂ • p) (by rw [inner_sub_right,inner_smul_right,hpp,mul_one,sub_self])
    rw [map_sub,map_smul,ha,smul_sub,smul_comm ⟪p,x⟫_ℂ a] at e
    exact sub_left_inj.mp e
  refine ⟨0,fun x => ?_⟩
  have h0 : x = 0 := Classical.byContradiction fun n => hn ⟨unit x,unit_norm n⟩
  simp [h0]

variable (A : Path E) (κ s : ℝ) {I : Set ℝ}

theorem transport (r : ℝ) (p x : E) :
    read A κ s p (A.U κ r s x) = read A κ r p x := by
  funext t
  rw [TorusRead.read,TorusRead.read,A.U_cocycle]

theorem on_diagonal (hk : κ ≠ 0) (ha : Active A I) {r : ℝ} (hr : r ∈ I) :
    ∃ p x : E, ‖p‖ = 1 ∧ ‖x‖ = 1 ∧ deriv (read A κ s p x) r ≠ 0 := by
  obtain ⟨p,q,hp,hq,ho,hn⟩ := ha r hr
  have h := TorusRead.choose_phase A κ r hk hp hq ho hn
  refine ⟨p,A.U κ r s (TorusRead.balanced p q (TorusRead.phase ⟪p,A.H r q⟫_ℂ)),hp,
    (A.U_norm _ _ _ _).trans h.unit,?_⟩
  rw [transport,h.derivative.deriv]
  exact h.nonzero

theorem forward (hn : NoReturn A κ I) {r t : ℝ} (hr : r ∈ I) (ht : t ∈ I) (h : r < t) :
    ∃ p x : E, ‖p‖ = 1 ∧ ‖x‖ = 1 ∧ read A κ s p x r ≠ read A κ s p x t := by
  by_contra hp
  push_neg at hp
  apply hn r hr t ht h
  refine scalar (A.U κ r t) fun x hx => ?_
  have he := hp x (A.U κ r s x) hx ((A.U_norm _ _ _ _).trans hx)
  rw [transport,TorusRead.read_initial,TorusRead.read,TorusRead.probability,
    TorusRead.probability,inner_self_eq_norm_sq_to_K,hx] at he
  have hu := (A.U_norm κ r t x).trans hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hu0 : A.U κ r t x ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  obtain ⟨z,_,hz⟩ := (norm_inner_eq_norm_iff (𝕜:=ℂ) hx0 hu0).mp (by
    rw [hx,hu,mul_one]
    simp at he
    nlinarith [norm_nonneg ⟪x,A.U κ r t x⟫_ℂ])
  exact ⟨z,hz⟩

theorem off_diagonal (hn : NoReturn A κ I) {r t : ℝ} (hr : r ∈ I) (ht : t ∈ I) (h : r ≠ t) :
    ∃ p x : E, ‖p‖ = 1 ∧ ‖x‖ = 1 ∧ read A κ s p x r ≠ read A κ s p x t := by
  rcases h.lt_or_gt with hlt|hgt
  · exact forward A κ s hn hr ht hlt
  obtain ⟨p,x,hp,hx,he⟩ := forward A κ s hn ht hr hgt
  exact ⟨p,x,hp,hx,he.symm⟩

#print axioms scalar
#print axioms on_diagonal
#print axioms off_diagonal

end ADM.Quantum.TorusTomography
