import GowdyBinaryBase

/-! # Coding consistent prefix weights by one uniform real variable

At each step the lower interval receives bit false and the upper interval
receives bit true. Every interval is half open, including the empty ones.
-/
noncomputable section
namespace ADM.Gowdy.Bits
open MeasureTheory Set
open Binary (append)
set_option maxHeartbeats 840000
set_option maxRecDepth 2800

def «prefix» (n : ℕ) (ω : ℕ → Bool) : Fin n → Bool := fun i => ω i.val

theorem prefix_measurable (n : ℕ) : Measurable (Bits.prefix n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem prefix_append (n : ℕ) (ω : ℕ → Bool) :
    Bits.prefix (n+1) ω = append (ω n) (Bits.prefix n ω) :=
  (Fin.snoc_init_self (Bits.prefix (n+1) ω)).symm

theorem cylinder_measurable (n : ℕ) (S : Finset (Fin n → Bool)) :
    MeasurableSet {ω | Bits.prefix n ω ∈ S} :=
  S.finite_toSet.measurableSet.preimage (prefix_measurable n)

variable (p : ∀ n : ℕ, (Fin n → Bool) → ℝ)

private def left : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n+1, e =>
      left n (Fin.init e) +
        if e (Fin.last n) then p (n+1) (append false (Fin.init e)) else 0

private theorem left_append (n : ℕ) (b : Bool) (e : Fin n → Bool) :
    left p (n+1) (append b e) =
      left p n e + if b then p (n+1) (append false e) else 0 := by
  simp only [left, Binary.append, Fin.init_snoc, Fin.snoc_last]

private def cut (n : ℕ) (e : Fin n → Bool) : ℝ := left p n e + p (n+1) (append false e)

private def code : ∀ n : ℕ, ℝ → (Fin n → Bool)
  | 0, _ => fun _ => false
  | n+1, x => append (if x < cut p n (code n x) then false else true) (code n x)

private theorem code_measurable (n : ℕ) : Measurable (code p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ht : Measurable (fun x => cut p n (code p n x)) :=
      (measurable_of_finite (cut p n)).comp ih
    have hb : Measurable (fun x => if x < cut p n (code p n x) then false else true) :=
      Measurable.ite (measurableSet_lt measurable_id ht) measurable_const measurable_const
    exact (measurable_of_finite (fun a : Bool × (Fin n → Bool) => append a.1 a.2)).comp
      (hb.prodMk ih)

private theorem code_append (n : ℕ) (x : ℝ) (b : Bool) (e : Fin n → Bool) :
    code p (n+1) x = append b e ↔
      code p n x = e ∧ (if x < cut p n e then false else true) = b := by
  rw [code, Binary.append, Binary.append, Fin.snoc_inj]
  exact and_congr_right fun h => by rw [h]

/-- The sequence obtained by following all the nested interval decisions. -/
def sample (x : ℝ) (n : ℕ) : Bool := code p (n+1) x (Fin.last n)

theorem sample_measurable : Measurable (sample p) :=
  measurable_pi_lambda _ fun n =>
    (measurable_pi_apply (Fin.last n)).comp (code_measurable p (n+1))

private theorem prefix_sample (n : ℕ) (x : ℝ) :
    Bits.prefix n (sample p x) = code p n x := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [prefix_append, ih]
    change append (code p (n+1) x (Fin.last n)) (code p n x) = code p (n+1) x
    simp only [code, Binary.append, Fin.snoc_last]

variable (hp : ∀ n e, 0 ≤ p n e) (h0 : ∀ e, p 0 e = 1)
  (hs : ∀ n e, p (n+1) (append false e) + p (n+1) (append true e) = p n e)

include hp h0 hs in
private theorem code_interval (n : ℕ) (e : Fin n → Bool) (x : ℝ) :
    x ∈ Ico (0:ℝ) 1 ∧ code p n x = e ↔ x ∈ Ico (left p n e) (left p n e + p n e) := by
  induction n with
  | zero => simp only [Subsingleton.elim (code p 0 x) e, and_true, left, h0, zero_add]
  | succ n ih =>
    obtain ⟨⟨b,f⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).surjective e
    change x ∈ Ico (0:ℝ) 1 ∧ code p (n+1) x = append b f ↔
      x ∈ Ico (left p (n+1) (append b f)) (left p (n+1) (append b f) + p (n+1) (append b f))
    rw [code_append, ← and_assoc, ih f, left_append, cut]
    have hf := hp (n+1) (append false f)
    have ht := hp (n+1) (append true f)
    have he := hs n f
    cases b with
    | false =>
      simp [mem_Ico]
      exact fun _ h => by linarith
    | true =>
      simp [mem_Ico]
      constructor
      · rintro ⟨⟨_,hu⟩,hl⟩
        exact ⟨hl,by linarith⟩
      · rintro ⟨hl,hu⟩
        exact ⟨⟨by linarith, by linarith⟩,hl⟩

/-- The pushforward is a probability for every encoder. Consistency gives
the requested finite laws in the next theorem. -/
def law : Measure (ℕ → Bool) :=
  (volume.restrict (Ico (0:ℝ) 1)).map (sample p)

instance law_prob : IsProbabilityMeasure (law p) := by
  haveI : IsProbabilityMeasure (volume.restrict (Ico (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  exact Measure.isProbabilityMeasure_map (sample_measurable p).aemeasurable

include hp h0 hs in
theorem law_single (n : ℕ) (e : Fin n → Bool) :
    (law p).real {ω | Bits.prefix n ω = e} = p n e := by
  have hm : MeasurableSet {ω | Bits.prefix n ω = e} :=
    (measurableSet_singleton e).preimage (prefix_measurable n)
  have ha : sample p ⁻¹' {ω | Bits.prefix n ω = e} ∩ Ico (0:ℝ) 1 =
      Ico (left p n e) (left p n e + p n e) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, prefix_sample]
    exact and_comm.trans (code_interval p hp h0 hs n e x)
  rw [law, map_measureReal_apply (sample_measurable p) hm,
    measureReal_restrict_apply (hm.preimage (sample_measurable p)), ha,
    Real.volume_real_Ico_of_le (le_add_of_nonneg_right (hp n e)), add_sub_cancel_left]

#print axioms Bits.prefix
#print axioms prefix_measurable
#print axioms prefix_append
#print axioms cylinder_measurable
#print axioms sample
#print axioms sample_measurable
#print axioms law
#print axioms law_prob
#print axioms law_single

end ADM.Gowdy.Bits
