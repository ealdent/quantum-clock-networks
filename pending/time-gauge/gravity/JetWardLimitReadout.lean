import JetWardLimitMoment

/-!
# What the regulated tests can exclude in a putative physical realization

No Hilbert spaces at distinct regulators are identified. The physical test
space can also be different. To conclude that a vector vanishes, it has to
belong to the closure of the span of tests, or the tests must be total.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1550000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {k : ℕ}
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem Fades.matrix {v x : ∀ n, E n} (hv : Fades v) (hx : Capped x) :
    Tendsto (fun n => ⟪x n,v n⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _))) ?_
  unfold Fades at hv
  simpa only [mul_zero] using hv.const_mul C

theorem Fades.read {v : ∀ n, E n} (hv : Fades v) {z : Z} {S : Set Z}
    (h : ∀ x ∈ S, ∃ y : ∀ n, E n, Capped y ∧
      Tendsto (fun n => ⟪y n,v n⟫_ℝ) atTop (𝓝 ⟪x,z⟫_ℝ))
    (x : Z) (hx : x ∈ closure (Submodule.span ℝ S : Set Z)) :
    ⟪x,z⟫_ℝ = 0 := by
  have hsub : (Submodule.span ℝ S : Set Z) ⊆ {w : Z | ⟪w,z⟫_ℝ = 0} := by
    intro w hw
    change w ∈ Submodule.span ℝ S at hw
    change ⟪w,z⟫_ℝ = 0
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y,hy,he⟩ := h w hw
      exact tendsto_nhds_unique he (hv.matrix hy)
    | zero => simp
    | add _ _ _ _ ih ik => rw [inner_add_left,ih,ik,zero_add]
    | smul _ _ _ ih => rw [real_inner_smul_left,ih,mul_zero]
  exact closure_minimal hsub (isClosed_eq (continuous_id.inner continuous_const)
    continuous_const) hx

/-- A would-be shift specified only through limiting matrix elements.
No bound on a word vector at a cutoff is needed unless it is a test bra. -/
theorem Ordered.readout (hd : Off A k) (hc : Second A k)
    (hr : Lower (out A k)) (hs : FullSpatial (out A k))
    (f g : R) (w : List R) (hw : w.length = k) {z : Z} {S : Set Z}
    (h : ∀ x ∈ S, ∃ y : ∀ n, E n, Capped y ∧
      Tendsto (fun n => ⟪y n,(A n).bracket f g ((A n).word w)⟫_ℝ)
        atTop (𝓝 ⟪x,z⟫_ℝ))
    (hz : z ∈ closure (Submodule.span ℝ S : Set Z)) :
    z = 0 :=
  inner_self_eq_zero.mp ((strong hd hc hr hs f g w hw).read h z hz)

/-- Same consequence in terms of a candidate limit of the normal-word
sector. Tests outside that sector are not included or needed here. -/
theorem Ordered.cyclic (hd : WeakAt A (k+2) k) (hc : Second A k)
    (hr : Smeared A) (hs : WeakHD A (k+2))
    (f g : R) (w : List R) (hw : w.length = k)
    (words : List R → Z) (shift : Z →ₗ[ℝ] Z)
    (hcaps : ∀ v, Capped (fun n => (A n).word v))
    (hread : ∀ v, Tendsto (fun n => ⟪(A n).word v,(A n).bracket f g ((A n).word w)⟫_ℝ)
        atTop (𝓝 ⟪words v,shift (words w)⟫_ℝ))
    (hz : shift (words w) ∈ closure (Submodule.span ℝ (range words) : Set Z)) :
    shift (words w) = 0 := by
  refine inner_self_eq_zero.mp ((regulated hd hc hr hs f g w hw).read ?_ _ hz)
  rintro _ ⟨v,rfl⟩
  exact ⟨_,hcaps v,hread v⟩

#print axioms Fades.read
#print axioms Ordered.readout
#print axioms Ordered.cyclic
end ADM.Quantum.JetWard.Regulated
