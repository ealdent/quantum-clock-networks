import SplitRecoveryPulseWeak
import SliceStoneWeak

/-! # Application to arbitrary strongly continuous cutoff unitary groups -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s e : ℕ → ℝ} {U : ℕ → ℝ → Slice.Pair.Op H}

/-- At zero, the derivative of each polynomial orbit is the prescribed shifted generator.
No differentiability is assumed of the measured orbit. -/
structure Generates (J : Poly β κ → H) (A : ℕ → Op β κ) (e : ℕ → ℝ)
    (U : ℕ → ℝ → Slice.Pair.Op H) : Prop where
  law : ∀ j, Slice.GroupLaw (U j)
  core : ∀ j u, HasDerivAt (fun t => U j t (J u))
    (-Complex.I • (J (A j u) - (e j:ℂ) • J u)) 0

omit [CompleteSpace H] in
theorem unitary_norm {W : ℝ → Slice.Pair.Op H} (hw : Slice.GroupLaw W) (t : ℝ) (x : H) :
    ‖W t x‖ = ‖x‖ := by
  have he := congrArg Complex.re (hw.inner t x x)
  have hn (v : H) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [hn,hn] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

omit [CompleteSpace H] in
theorem Generates.pulse (hu : Generates J A e U) (x : ℕ → H) :
    Pulse J A (fun j => e j) (fun j t => U j t (x j)) := by
  constructor
  · intro j
    exact (hu.law j).joint.comp (continuous_id.prodMk continuous_const)
  intro j u t
  let w := J (A j u) - (e j:ℂ) • J u
  have hd : HasDerivAt (fun r => U j (-r) (J u)) (Complex.I • U j (-t) w) t := by
    have hh := ((hu.law j).at_time (hu.core j u) (-t)).scomp
      (h:=fun r : ℝ => -r) t (hasDerivAt_id' t).fun_neg
    simpa only [Function.comp_def,map_smul,map_neg,neg_smul,one_smul,neg_neg] using hh
  have ht := hd.inner ℂ (hasDerivAt_const t (x j))
  rw [inner_zero_right,zero_add] at ht
  simp only [inner_smul_left,Complex.conj_I,
    (hu.law j).reverse_inner] at ht
  unfold w at ht
  simp only [inner_sub_left,inner_smul_left,Complex.conj_ofReal] at ht
  exact ht

theorem Generates.no_unitary_limit (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) {v : H} (hv : v ≠ 0)
    {W : ℝ → Slice.Pair.Op H} (hw : Slice.GroupLaw W) {a b : ℝ} (hab : a < b) :
    ¬ (∀ᵐ t : ℝ, t ∈ Ioo a b → ∀ w : H,
        Tendsto (fun j => ⟪w,U j t v⟫_ℂ) atTop (𝓝 ⟪w,W t v⟫_ℂ)) := by
  obtain ⟨t,hat,htb⟩ := exists_between hab
  refine (hu.pulse fun _ => v).no_weak_orbit hJ ha h hs (C:=‖v‖)
    (fun j r => (unitary_norm (hu.law j) r v).le)
    (fun j r _ => (unitary_norm (hu.law j) r v).trans (unitary_norm hw r v).symm)
    ⟨t,⟨hat,htb⟩,?_⟩ ?_
  · exact norm_pos_iff.mp ((unitary_norm hw t v).symm ▸ norm_pos_iff.mpr hv)
  exact (hw.joint.comp (continuous_id.prodMk continuous_const)).continuousOn

#print axioms Generates
#print axioms unitary_norm
#print axioms Generates.pulse
#print axioms Generates.no_unitary_limit
end ADM.SplitWick.Recovery
