import ScalarWardLayer

/-! # Positivity kills the exceptional first-order differences inside each Gram leg -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

variable {l : Filter ℕ} [l.NeBot] {J : Functional (Both ι)}
local notation "L" => (Sum.inl : ι → Both ι)
local notation "R₂" => (Sum.inr : ι → Both ι)

theorem evaluate_left (o i : ι) (h : R) (T : Net ι E) (n : ℕ) (f : Both ι → R) :
    linear (kernel T) n ((slots (L o)).gap (L i) h (pure f)) =
    ⟪slide o i h (T n) (fst f),T n (snd f)⟫_ℝ := by
  simp only [slide_pure,slide,map_sub,linear_pure,kernel_apply,fst_left,snd_left,inner_sub_left]
  rfl

theorem evaluate_both (o i : ι) (h : R) (T : Net ι E) (n : ℕ) (f : Both ι → R) :
    linear (kernel T) n ((slots (L o)).gap (L i) h
      ((slots (R₂ o)).gap (R₂ i) h (pure f))) =
    ⟪slide o i h (T n) (fst f),slide o i h (T n) (snd f)⟫_ℝ := by
  rw [slide_pure,slide,map_sub,map_sub,evaluate_left,evaluate_left,
    fst_right,fst_right,snd_right,snd_right,← inner_sub_right]
  rfl

theorem Limit.positive (hj : Limit T l J) (hc : Caps T)
    (hk : (slots (L o)).layer 2 ⊓ patch q ≤ LinearMap.ker J)
    (i : ι) (v : R) (hv : Coord v) {x : Tensor (Both ι)} (hx : InPatch q x) :
    J ((slots (L o)).gap (L i) v x) = 0 := by
  induction hx with
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]
  | zero => simp
  | smul r _ ih => rw [map_smul,map_smul,ih,smul_zero]
  | tensor f hf =>
    let y := pure (glue (fst f) (fst f))
    have hy : InPatch q y := by
      apply InPatch.tensor
      intro j
      cases j with
      | inl k | inr k => exact hf (L k)
    have hz (j : Both ι) :
        J ((slots (L o)).gap (L i) v ((slots (L o)).gap j v y)) = 0 :=
      LinearMap.mem_ker.mp (hk ⟨Slots.Level.jump _ hv (Slots.Level.jump _ hv (.base y)),
        (hy.jump _ _ _).jump _ _ _⟩)
    have hm : (slots (R₂ o)).gap (R₂ i) v y =
        (slots (L o)).gap (R₂ i) v y - (slots (L o)).gap (R₂ o) v y := by
      simp only [Slots.gap_apply,slots]
      abel
    have ht := hj ((slots (L o)).gap (L i) v ((slots (R₂ o)).gap (R₂ i) v y))
    have h0 : J ((slots (L o)).gap (L i) v ((slots (R₂ o)).gap (R₂ i) v y)) = 0 := by
      rw [hm,map_sub,map_sub,hz,hz,sub_self]
    rw [h0] at ht
    simp only [y,evaluate_both,fst_glue,snd_glue,real_inner_self_eq_norm_sq] at ht
    have hh : Tendsto (fun n => ‖slide o i v (T n) (fst f)‖) l (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt
    apply tendsto_nhds_unique (hj _)
    simp only [evaluate_left]
    exact (hc (snd f)).inner_zero hh

theorem Invariant.slide [Fintype ι] (h : Invariant (L o) q J)
    (hj : Limit T l J) (hc : Caps T)
    (hk : (slots (L o)).layer 2 ⊓ patch q ≤ LinearMap.ker J)
    (i : ι) (u : R) {x : Tensor (Both ι)} (hx : InPatch q x) :
    J ((slots (L o)).gap (L i) u x) = 0 := by
  have gain (a v : R) (hv : Coord v) : J ((slots (L o)).gap (L i) (a*d v) x) = 0 := by
    let w : Both ι → ℝ := fun _ => 0
    have hz := h a _ (hx.jump (L o) (L i) v)
    have he : (slots (L o)).action w a ((slots (L o)).gap (L i) v x) =
        (slots (L o)).gap (L i) v ((slots (L o)).action w a x) +
        (slots (L o)).gap (L i) (a*d v) x := by
      rw [Slots.gap_apply,map_sub,Slots.action_m,Slots.action_m,
        Slots.gap_apply,Slots.gap_apply]
      abel
    change J ((slots (L o)).action w a _) = _ at hz
    rw [he,map_add,hj.positive hc hk i v hv (hx.action _ w a),zero_add] at hz
    exact hz
  have hu : u = (u*c)*d s + (-(u*s))*d c := by
    rw [ds,dc]
    have hh : s^2+c^2=1 := circle 0
    calc
      u = u*(s^2+c^2) := by rw [hh,mul_one]
      _ = _ := by ring
  rw [hu,Slots.gap_add,map_add,gain _ s .sin,gain _ c .cos,add_zero]

#print axioms Limit.positive
#print axioms Invariant.slide
end ADM.Quantum.ScalarWard.Depth
