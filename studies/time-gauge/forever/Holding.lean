import Onward
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Solutions of the whole constraint with waves that come in for ever. A solution has a growing
   and a shrinking part. Each one moves by itself, up to what the change of the energies adds. A wave
   that has not come in stays quiet. -/
namespace Holding
open Filter Topology Complex Bracket Comoving Pairs Throng Onward ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The constraint** x' = k s y, y' = -k s (x + K x + b H x), from the size s₁ on. -/
structure Solves (W : Sky F) (x y : ℝ → F) (s₁ : ℝ) : Prop where
  start : W.s₀ ≤ s₁
  first : ∀ s, s₁ ≤ s → HasDerivWithinAt x (((W.k * s : ℝ) : ℂ) • y s) (Set.Ici s₁) s
  second : ∀ s, s₁ ≤ s → HasDerivWithinAt y (-(((W.k * s : ℝ) : ℂ) • (x s + W.Q s (x s)))) (Set.Ici s₁) s

theorem Solves.later {W : Sky F} {x y : ℝ → F} {s₁ s₂ : ℝ} (S : Solves W x y s₁) (st : s₁ ≤ s₂) : Solves W x y s₂ :=
  ⟨S.start.trans st, fun s hs => (S.first s (st.trans hs)).mono (Set.Ici_subset_Ici.mpr st), fun s hs => (S.second s (st.trans hs)).mono (Set.Ici_subset_Ici.mpr st)⟩

/-- At the size s all waves from the number o on are in their quiet states. -/
def Still (W : Sky F) (x y : ℝ → F) (s o : ℝ) : Prop := ∀ σ (j : ℕ), o ≤ j → W.d σ j s (x s) = 0 ∧ W.d σ j s (y s) = 0

omit [CompleteSpace F] in
theorem sq_rate {g : ℝ → F} {g' : F} {D : Set ℝ} {s : ℝ} (h : HasDerivWithinAt g g' D s) : HasDerivWithinAt (fun s => ‖g s‖ ^ 2) (2 * (inner ℂ (g s) g').re) D s := by
  have h2 := (reCLM.hasFDerivAt (x := inner ℂ (g s) (g s))).comp_hasDerivWithinAt s (h.inner ℂ h)
  have e : (fun s => ‖g s‖ ^ 2) = fun s => (reCLM ∘ fun s => inner ℂ (g s) (g s)) s := by
    funext s; simp only [Function.comp_apply, reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e]
  refine h2.congr_deriv ?_
  have s2 : (inner ℂ g' (g s)).re = (inner ℂ (g s) g').re := inner_re_symm (𝕜 := ℂ) _ _
  simp only [reCLM_apply, add_re, s2]; ring

variable {W : Sky F} {x y : ℝ → F} {s₁ : ℝ}

/-- What takes a wave that has not come in back to its quiet state commutes with all energies. -/
theorem alone (h : W.Holds) (σ : Bool) {j : ℕ} {s : ℝ} (hs : W.s₀ ≤ s) (l : W.ν * s ^ 2 ≤ j) : Commute (W.d σ j s) (W.Q s) ∧ Commute (W.d σ j s) (W.Q' s) := by
  have ne : ∀ i ∈ Finset.range (W.count s), j ≠ i := fun i hi e => by
    have h1 : i < W.count s := Finset.mem_range.mp hi
    have h2 : W.count s ≤ j := Nat.ceil_le.mpr l
    omega
  have hH := (h.matter σ j s hs).symm
  unfold Sky.Q Sky.Q'
  rw [h.K_is σ hs le_rfl, h.K'_is σ hs le_rfl]
  constructor
  · exact (Commute.sum_right _ _ _ fun i hi => d_wave (d := fun j => W.d σ j s) (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (h.two σ s hs) (ne i hi)).add_right (hH.smul_right _)
  · exact (Commute.sum_right _ _ _ fun i hi => d_wave (d := fun j => W.d σ j s) (δ := fun j => W.δ' σ j s) (z := fun j => W.z' σ j s) (h.two σ s hs) (ne i hi)).add_right (hH.smul_right _)

/-- **A wave that has not come in stays quiet.** -/
theorem stays (h : W.Holds) (S : Solves W x y s₁) {σ : Bool} {j : ℕ} {t : ℝ} (st : s₁ ≤ t) (l : W.ν * t ^ 2 ≤ j) (q : W.d σ j s₁ (x s₁) = 0 ∧ W.d σ j s₁ (y s₁) = 0) :
    W.d σ j t (x t) = 0 ∧ W.d σ j t (y t) = 0 := by
  have p1 := h.pos S.start; have kp := h.k0; have νp := h.ν0
  set p : ℝ → F := fun s => W.d σ j s (x s) with hp
  set g : ℝ → F := fun s => W.d σ j s (y s) with hg
  have d0 : ∀ s ∈ Set.Icc s₁ t, ∀ {f : ℝ → F} {f' : F}, HasDerivWithinAt f f' (Set.Ici s₁) s → HasDerivWithinAt (fun s => W.d σ j s (f s)) (W.d σ j s f') (Set.Ici s₁) s := fun s hs f f' hf => by
    have hs0 := S.start.trans hs.1
    have ls : W.ν * s ^ 2 ≤ j := le_trans (by have := p1.trans_le hs.1; gcongr; exact hs.2) l
    have h1 := ((h.along σ j).later S.start).rate s hs.1
    rw [Rooted.br_zero.mpr (alone h σ hs0 ls).1, smul_zero] at h1
    have h2 := ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h1).clm_apply hf
    refine h2.congr_deriv ?_
    rw [map_zero, zero_apply, zero_add]; rfl
  have dp : ∀ s ∈ Set.Icc s₁ t, HasDerivWithinAt p (((W.k * s : ℝ) : ℂ) • g s) (Set.Ici s₁) s := fun s hs => (d0 s hs (S.first s hs.1)).congr_deriv (map_smul _ _ _)
  have dg : ∀ s ∈ Set.Icc s₁ t, HasDerivWithinAt g (-(((W.k * s : ℝ) : ℂ) • (p s + W.Q s (p s)))) (Set.Ici s₁) s := fun s hs => (d0 s hs (S.second s hs.1)).congr_deriv (by
    have hs0 := S.start.trans hs.1
    have ls : W.ν * s ^ 2 ≤ j := le_trans (by have := p1.trans_le hs.1; gcongr; exact hs.2) l
    have c : W.d σ j s (W.Q s (x s)) = W.Q s (W.d σ j s (x s)) := congrArg (fun T : F →L[ℂ] F => T (x s)) (alone h σ hs0 ls).1.eq
    rw [map_neg, map_smul, map_add, c])
  have E : ‖p t‖ ^ 2 + ‖g t‖ ^ 2 ≤ 0 := by
    have dE : ∀ s ∈ Set.Icc s₁ t, HasDerivWithinAt (fun s => (‖p s‖ ^ 2 + ‖g s‖ ^ 2) * Real.exp (-(W.k * t) * s))
        ((2 * (inner ℂ (p s) (((W.k * s : ℝ) : ℂ) • g s)).re + 2 * (inner ℂ (g s) (-(((W.k * s : ℝ) : ℂ) • (p s + W.Q s (p s))))).re) * Real.exp (-(W.k * t) * s) + (‖p s‖ ^ 2 + ‖g s‖ ^ 2) * (Real.exp (-(W.k * t) * s) * (-(W.k * t)))) (Set.Ici s₁) s := fun s hs => by
      have h1 : HasDerivAt (fun s => Real.exp (-(W.k * t) * s)) (Real.exp (-(W.k * t) * s) * (-(W.k * t))) s := by
        have := ((hasDerivAt_id s).const_mul (-(W.k * t))).exp
        simpa using this
      exact ((sq_rate (dp s hs)).add (sq_rate (dg s hs))).mul h1.hasDerivWithinAt
    have key := image_le_of_deriv_right_le_deriv_boundary (B := fun _ => (0 : ℝ)) (B' := fun _ => 0)
      (fun s hs => ((dE s hs).continuousWithinAt.mono Set.Icc_subset_Ici_self)) (fun s hs => (dE s ⟨hs.1, hs.2.le⟩).mono (Set.Ici_subset_Ici.mpr hs.1))
      (by have h1 : p s₁ = 0 := q.1
          have h2 : g s₁ = 0 := q.2
          simp [h1, h2]) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _) (fun s hs => by
        have sp := p1.trans_le hs.1
        have hs0 := S.start.trans hs.1
        have e1 : (inner ℂ (p s) (((W.k * s : ℝ) : ℂ) • g s)).re = W.k * s * (inner ℂ (p s) (g s)).re := by rw [inner_smul_right, re_ofReal_mul]
        have e2 : (inner ℂ (g s) (-(((W.k * s : ℝ) : ℂ) • (p s + W.Q s (p s))))).re = -(W.k * s * ((inner ℂ (p s) (g s)).re + (inner ℂ (g s) (W.Q s (p s))).re)) := by
          have sy : (inner ℂ (g s) (p s)).re = (inner ℂ (p s) (g s)).re := inner_re_symm (𝕜 := ℂ) _ _
          rw [inner_neg_right, inner_smul_right, neg_re, re_ofReal_mul, inner_add_right, add_re, sy]
        have b1 : -(inner ℂ (g s) (W.Q s (p s))).re ≤ 1 / 2 * (‖p s‖ * ‖g s‖) := by
          have h1 := (abs_re_le_norm (inner ℂ (g s) (W.Q s (p s)))).trans (norm_inner_le_norm (g s) (W.Q s (p s)))
          have h2 := ((W.Q s).le_opNorm (p s)).trans (mul_le_mul_of_nonneg_right (h.Q_le hs0) (norm_nonneg _))
          have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (g s))
          have := neg_abs_le (inner ℂ (g s) (W.Q s (p s))).re
          linarith
        have b2 : ‖p s‖ * ‖g s‖ ≤ ‖p s‖ ^ 2 + ‖g s‖ ^ 2 := by nlinarith [sq_nonneg (‖p s‖ - ‖g s‖), sq_nonneg (‖p s‖), sq_nonneg (‖g s‖)]
        have ex := Real.exp_pos (-(W.k * t) * s)
        rw [e1, e2]
        have b3 : 2 * (W.k * s * (inner ℂ (p s) (g s)).re) + 2 * -(W.k * s * ((inner ℂ (p s) (g s)).re + (inner ℂ (g s) (W.Q s (p s))).re)) ≤ W.k * t * (‖p s‖ ^ 2 + ‖g s‖ ^ 2) := by
          calc _ = W.k * s * (2 * -(inner ℂ (g s) (W.Q s (p s))).re) := by ring
            _ ≤ W.k * s * (‖p s‖ ^ 2 + ‖g s‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ ≤ _ := by gcongr; exact hs.2.le
        nlinarith) (Set.right_mem_Icc.mpr st)
    have ex := Real.exp_pos (-(W.k * t) * t)
    by_contra n; push_neg at n
    exact absurd key (not_le.mpr (mul_pos n ex))
  have a1 : ‖p t‖ = 0 := by nlinarith [sq_nonneg ‖p t‖, sq_nonneg ‖g t‖, norm_nonneg (p t)]
  have a2 : ‖g t‖ = 0 := by nlinarith [sq_nonneg ‖p t‖, sq_nonneg ‖g t‖, norm_nonneg (g t)]
  exact ⟨norm_eq_zero.mp a1, norm_eq_zero.mp a2⟩

/-- The root of 1 + K + b H and its rate of change. -/
def Root (W : Sky F) (B B' : ℝ → F →L[ℂ] F) : Prop := ∀ s, W.s₀ ≤ s → star (B s) = B s ∧ B s * B s = 1 + W.Q s ∧ ‖B s - 1‖ ≤ 1 / 2 ∧
    B s * B' s + B' s * B s = W.Q' s ∧ HasDerivWithinAt B (B' s) (Set.Ici W.s₀) s

/-- **The growing and the shrinking part**, B x + i y and B x - i y. -/
noncomputable def part (B : ℝ → F →L[ℂ] F) (x y : ℝ → F) (σ : Bool) (s : ℝ) : F := B s (x s) + ((sign σ : ℂ) * I) • y s

omit [CompleteSpace F] in
theorem both (B : ℝ → F →L[ℂ] F) (x y : ℝ → F) (s : ℝ) : B s (x s) = (1 / 2 : ℂ) • (part B x y true s + part B x y false s) := by
  simp only [part, sign]; push_cast; module

/-- **Each part moves by itself**, up to what the change of the root adds. -/
theorem moves {B B' : ℝ → F →L[ℂ] F} (r : Root W B B') (S : Solves W x y s₁) (σ : Bool) :
    Moves (part B x y σ) (fun s => B' s (x s)) B W.Q (W.pace σ) s₁ where
  root s hs := (r s (S.start.trans hs)).2.1
  near s hs := (r s (S.start.trans hs)).2.2.1
  symm s hs a b := by
    have h1 := (r s (S.start.trans hs)).1
    calc _ = inner ℂ ((star (B s)) a) b := by rw [h1]
      _ = _ := by rw [star_eq_adjoint, adjoint_inner_left]
  rate s hs := by
    obtain ⟨_, sq, _, _, dB⟩ := r s (S.start.trans hs)
    have h1 := ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (dB.mono (Set.Ici_subset_Ici.mpr S.start))).clm_apply (S.first s hs)
    refine (h1.add ((S.second s hs).const_smul ((sign σ : ℂ) * I))).congr_deriv ?_
    change (B' s) (x s) + B s (((W.k * s : ℝ) : ℂ) • y s) + ((sign σ : ℂ) * I) • -(((W.k * s : ℝ) : ℂ) • (x s + W.Q s (x s))) = -((I * (W.pace σ s : ℝ)) • B s (B s (x s) + ((sign σ : ℂ) * I) • y s)) + B' s (x s)
    have e : B s (B s (x s)) = x s + W.Q s (x s) := congrArg (fun T : F →L[ℂ] F => T (x s)) sq
    have g : (sign σ : ℂ) * (sign σ : ℂ) = 1 := by exact_mod_cast sign_sq σ
    rw [map_add, e, map_smul, map_smul, Sky.pace]
    push_cast
    have c1 : (I * ((sign σ : ℂ) * ((W.k : ℂ) * s))) * ((sign σ : ℂ) * I) = -((W.k : ℂ) * s) := by
      linear_combination ((W.k : ℂ) * s * I * I) * g + ((W.k : ℂ) * s) * I_mul_I
    rw [smul_add (I * ((sign σ : ℂ) * ((W.k : ℂ) * s))), smul_smul (I * ((sign σ : ℂ) * ((W.k : ℂ) * s))), c1]
    module

/-- A wave that has not come in is not touched by what one part adds to the other. -/
theorem untouched (h : W.Holds) {B B' : ℝ → F →L[ℂ] F} (r : Root W B B') {σ : Bool} {j : ℕ} {s : ℝ} (hs : W.s₀ ≤ s) (l : W.ν * s ^ 2 ≤ j) (q : W.d σ j s (x s) = 0) :
    W.d σ j s (B' s (x s)) = 0 := by
  obtain ⟨_, sq, near, hB, _⟩ := r s hs
  have c := alone h σ hs l
  have c' := Rooted.with_rate near hB (Rooted.with_root near sq c.1) c.2
  have : W.d σ j s (B' s (x s)) = B' s (W.d σ j s (x s)) := congrArg (fun T : F →L[ℂ] F => T (x s)) c'.eq
  rw [this, q, map_zero]

/-- The same for the parts themselves. -/
theorem part_still (h : W.Holds) {B B' : ℝ → F →L[ℂ] F} (r : Root W B B') {σ τ : Bool} {j : ℕ} {s : ℝ} (hs : W.s₀ ≤ s) (l : W.ν * s ^ 2 ≤ j)
    (q : W.d σ j s (x s) = 0 ∧ W.d σ j s (y s) = 0) : W.d σ j s (part B x y τ s) = 0 := by
  obtain ⟨_, sq, near, _, _⟩ := r s hs
  have c := Rooted.with_root near sq (alone h σ hs l).1
  have : W.d σ j s (B s (x s)) = B s (W.d σ j s (x s)) := congrArg (fun T : F →L[ℂ] F => T (x s)) c.eq
  rw [part, map_add, map_smul, this, q.1, q.2, map_zero, smul_zero, add_zero]

#print axioms stays
#print axioms moves
#print axioms untouched
#print axioms part_still
end Holding
