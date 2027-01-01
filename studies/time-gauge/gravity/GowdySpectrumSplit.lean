import GowdySpectrumReadout

/-!
# Attenuating the coherent amplitudes

At site `i` send the coherent label into two copies with scale factors
`keep n i` and `leak n i`. Their squared sum is one. The Gram matrix
therefore factors, including the full symplectic phase.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


def keep (n i : ℕ) : ℝ := if i < n then (n:ℝ) / ((n:ℝ)+1) else 0

def leak (n i : ℕ) := Real.sqrt (1-(keep n i)^2)

theorem keep_nonneg (n i : ℕ) : 0 ≤ keep n i := by
  unfold keep
  split_ifs <;> positivity

theorem keep_lt (n i : ℕ) : keep n i < 1 := by
  unfold keep
  split_ifs
  · rw [div_lt_one (by positivity)]
    linarith
  · exact zero_lt_one

theorem keep_sq_lt (n i : ℕ) : (keep n i)^2 < 1 := by
  nlinarith [keep_nonneg n i,keep_lt n i]

theorem leak_pos (n i : ℕ) : 0 < leak n i :=
  Real.sqrt_pos.mpr (sub_pos.mpr (keep_sq_lt n i))

theorem split_sq (n i : ℕ) : leak n i ^ 2 + keep n i ^ 2 = 1 := by
  rw [leak,Real.sq_sqrt (sub_nonneg.mpr (keep_sq_lt n i).le),sub_add_cancel]

def scale (a : ℝ) (z : Label) : Label := ⟨a*z.q,a*z.p,a*z.r,a*z.s⟩

@[simp] theorem scale_zero (z : Label) : scale 0 z = origin := by simp [scale,origin]
@[simp] theorem scale_one (z : Label) : scale 1 z = z := by simp [scale]
@[simp] theorem scale_origin (a : ℝ) : scale a origin = origin := by simp [scale,origin]

def damp (a : ℕ → ℝ) (w : Modes) : Modes :=
  ⟨fun i => scale (a i) (w.val i),by
    obtain ⟨N,e⟩ := w.property
    exact ⟨N,fun i hi => by dsimp only; rw [e i hi,scale_origin]⟩⟩

theorem damp_zero (a : ℕ → ℝ) (w : Modes) {i : ℕ} (hi : w.val i = origin) :
    (damp a w).val i = origin := by
  change scale _ _ = _
  rw [hi,scale_origin]

theorem gram_split {a b : ℝ} (h : a^2+b^2=1) (z w : Label) :
    ⟪coherent z,coherent w⟫_ℂ =
      ⟪coherent (scale a z),coherent (scale a w)⟫_ℂ *
      ⟪coherent (scale b z),coherent (scale b w)⟫_ℂ := by
  simp only [coherent_gram]
  rw [mul_mul_mul_comm,← phase_add,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  · unfold Label.symp scale
    dsimp only
    linear_combination ((z.p*w.q-z.q*w.p+(z.s*w.r-z.r*w.s))/2) * h
  · congr 1
    unfold Label.distanceSq scale
    dsimp only
    linear_combination (((w.q-z.q)^2+(w.p-z.p)^2+((w.r-z.r)^2+(w.s-z.s)^2))/4) * h

theorem gram_exchange {a b : ℝ} (h : a^2+b^2=1) (z w : Label) :
    ⟪coherent origin,coherent (scale a w)⟫_ℂ * ⟪coherent z,coherent (scale b w)⟫_ℂ =
    ⟪coherent (scale a z),coherent origin⟫_ℂ * ⟪coherent (scale b z),coherent w⟫_ℂ := by
  simp only [coherent_gram]
  rw [mul_mul_mul_comm,← phase_add,← Complex.ofReal_mul,← Real.exp_add,
    mul_mul_mul_comm (phase _) _,← phase_add,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  · simp only [Label.symp,scale,origin]
    ring
  · congr 1
    simp only [Label.distanceSq,scale,origin]
    linear_combination ((z.q^2+z.p^2+z.r^2+z.s^2-w.q^2-w.p^2-w.r^2-w.s^2)/4) * h

theorem gen_gram (w z : Modes) {N : ℕ}
    (hw : ∀ i ≥ N, w.val i = origin) (hz : ∀ i ≥ N, z.val i = origin) :
    ⟪gen w,gen z⟫_ℂ =
      ∏ i ∈ Finset.range N, ⟪coherent (w.val i),coherent (z.val i)⟫_ℂ := by
  refine inner_ket (pack w) (pack z) ?_ ?_
  · intro i hi
    change coherent (w.val i) = _
    rw [hw i hi,coherent_origin]
    rfl
  · intro i hi
    change coherent (z.val i) = _
    rw [hz i hi,coherent_origin]
    rfl

def env (n : ℕ) (w : Modes) := gen (damp (leak n) w)
def sys (n : ℕ) (w : Modes) := gen (damp (keep n) w)

theorem gen_split (n : ℕ) (w z : Modes) : ⟪gen w,gen z⟫_ℂ =
    ⟪env n w,env n z⟫_ℂ * ⟪sys n w,sys n z⟫_ℂ := by
  obtain ⟨N,hN⟩ := w.property
  obtain ⟨M,hM⟩ := z.property
  have hw (i) (hi : max N M ≤ i) := hN i ((le_max_left _ _).trans hi)
  have hz (i) (hi : max N M ≤ i) := hM i ((le_max_right _ _).trans hi)
  unfold env sys
  rw [gen_gram _ _ hw hz,gen_gram (N := max N M) _ _
        (fun i hi => damp_zero _ _ (hw i hi)) (fun i hi => damp_zero _ _ (hz i hi)),
      gen_gram (N := max N M) _ _ (fun i hi => damp_zero _ _ (hw i hi))
        (fun i hi => damp_zero _ _ (hz i hi)),← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => gram_split (split_sq n i) (w.val i) (z.val i)

theorem gen_exchange (n : ℕ) (w z : Modes) :
    ⟪gen rest,env n z⟫_ℂ * ⟪gen w,sys n z⟫_ℂ =
    ⟪env n w,gen rest⟫_ℂ * ⟪sys n w,gen z⟫_ℂ := by
  obtain ⟨N,hN⟩ := w.property
  obtain ⟨M,hM⟩ := z.property
  have hw (i) (hi : max N M ≤ i) := hN i ((le_max_left _ _).trans hi)
  have hz (i) (hi : max N M ≤ i) := hM i ((le_max_right _ _).trans hi)
  have hr (i) (_ : max N M ≤ i) : rest.val i = origin := rfl
  unfold env sys
  rw [gen_gram _ _ hr (fun i hi => damp_zero _ _ (hz i hi)),
      gen_gram _ _ hw (fun i hi => damp_zero _ _ (hz i hi)),
      gen_gram _ _ (fun i hi => damp_zero _ _ (hw i hi)) hr,
      gen_gram _ _ (fun i hi => damp_zero _ _ (hw i hi)) hz,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => gram_exchange (split_sq n i) (w.val i) (z.val i)

#print axioms gen_split
#print axioms gen_exchange
end ADM.Gowdy.Operator.Spectrum.Regular
