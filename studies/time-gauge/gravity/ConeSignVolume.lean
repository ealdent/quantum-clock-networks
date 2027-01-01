import ConeSignTail

/-! # The tensor position law distinguishes all positive volumes

For the selected starts and a real nonnegative packet, even the
ambiguity between V and its reciprocal disappears. This concerns
the exact probability law, not a single position sample. -/
noncomputable section
namespace ADM.Cone.Volume
open KG Set
set_option maxHeartbeats 1100000

variable {g : ℝ → ℂ} {Ψ : Field} {v κ q B V W : ℝ}

theorem U_reflection (κ : ℝ) (hq : 0 ≤ q) (s x : ℝ) (hs : 0 ≤ s) :
    U κ q (-s,x) ≤ U κ q (s,x) := by
  have h1 : Real.exp (2 * -s) ≤ Real.exp (2*s) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (4 * -s / 3) ≤ Real.exp (4*s/3) := Real.exp_le_exp.mpr (by linarith)
  unfold U
  exact sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg κ))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hq) (sq_nonneg x))) le_rfl

theorem reflected_tail_ne (hv : 0 < v) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (he : RightEdge g B) (hpos : Sign.Positive g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) (hW : 0 < W)
    (hs : 0 < Real.log V) (hw : Real.log W = -Real.log V) :
    tail (slice Ψ V) ≠ tail (slice Ψ W) := by
  intro h
  obtain ⟨hf, sf⟩ := slice_regular hv.ne' hg sg hp hi hV
  obtain ⟨hf', sf'⟩ := slice_regular hv.ne' hg sg hp hi hW
  have e := norm_ratio_of_tail_eq hf sf (slice_edge hv.ne' hg he hp hi hV)
    hf' sf' (slice_edge hv.ne' hg he hp hi hW) h
  let R := Real.sqrt (mass (slice Ψ V) / mass (slice Ψ W))
  apply evolve_no_norm_multiple hv (U_c1 κ q) (U_reflection κ hq) κ hg he hpos hs
    (R * Real.exp (Real.log W / 2) / Real.exp (Real.log V / 2))
  intro x
  have hx : ‖slice Ψ V x‖ = R * ‖slice Ψ W x‖ := e x
  rw [slice_data hv.ne' hg hp hi hV, slice_data hv.ne' hg hp hi hW] at hx
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx
  rw [← hw]
  apply mul_left_cancel₀ (Real.exp_pos (Real.log V / 2)).ne'
  rw [hx]
  field_simp

/-- For any two distinct positive volumes some open half-line has
different conditional probabilities. -/
theorem tail_injective (hv : 0 < v) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (hne : g ≠ 0) (hpos : Sign.Positive g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) :
    InjOn (fun V => tail (slice Ψ V)) (Ioi 0) := by
  intro V hV W hW he
  have hb := RightEdge.of_compact sg hne
  have hvp : 0 < V := hV
  have hwp : 0 < W := hW
  rcases elapsed_branches hv.ne' hg sg hne hp hi hvp hwp (congrArg endpoint he) with e|e
  · exact e
  have hlog : Real.log V = -Real.log W := by rw [e,Real.log_inv]
  rcases lt_trichotomy (Real.log V) 0 with hn|hz|hp'
  · exact False.elim (reflected_tail_ne hv hq hg sg hb hpos hp hi hwp hvp
      (by linarith) hlog he.symm)
  · exact Real.log_injOn_pos hvp hwp (by linarith)
  · exact False.elim (reflected_tail_ne hv hq hg sg hb hpos hp hi hvp hwp
      hp' (by linarith) he)

theorem halfline_distinguishes (hv : 0 < v) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (hne : g ≠ 0) (hpos : Sign.Positive g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ)
    (hV : 0 < V) (hW : 0 < W) (hneVW : V ≠ W) :
    ∃ r, tail (slice Ψ V) r ≠ tail (slice Ψ W) r :=
  Function.ne_iff.mp fun h => hneVW (tail_injective hv hq hg sg hne hpos hp hi hV hW h)

theorem tensor_signed_clock {M : ℝ} (hm : 0 < M) (c : ℝ) (k : ℕ)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g) :
    ∃ Ψ, Physical (speed M) (M*c) (coupling M k) Ψ ∧ Starts (M*c) g Ψ ∧
      InjOn (fun V => tail (slice Ψ V)) (Ioi 0) := by
  obtain ⟨Ψ,hp,hi,_⟩ := physical_tensor hm c k hg
  exact ⟨Ψ,hp,hi,tail_injective (speed_pos hm) (coupling_nonneg hm k) hg sg hne hpos hp hi⟩

#print axioms U_reflection
#print axioms reflected_tail_ne
#print axioms tail_injective
#print axioms halfline_distinguishes
#print axioms tensor_signed_clock
end ADM.Cone.Volume
