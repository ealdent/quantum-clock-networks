import VolumeLaw
import VolumeSymbol

/-! # Reading an unsigned log-volume interval from the tensor distribution -/
noncomputable section
namespace ADM.Cone.Volume
open KG MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 800000

def slice (Ψ : Field) (V : ℝ) (x : ℝ) := Ψ (V,x)

def elapsed (v : ℝ) (base now : ℝ → ℝ) := (endpoint now - endpoint base) / |v|

variable {g : ℝ → ℂ} {v V W κ q B : ℝ} {Ψ : Field}

theorem edge_mul {c : ℂ} (hc : c ≠ 0) (he : RightEdge g B) :
    RightEdge (fun x => c * g x) B := by
  refine ⟨fun x hx => by simp [he.vanish _ hx],fun a ha => ?_⟩
  obtain ⟨x,hx,hg⟩ := he.approach a ha
  exact ⟨x,hx,mul_ne_zero hc hg⟩

theorem slice_data (hv : v ≠ 0) (hg : ContDiff ℝ 2 g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) :
    slice Ψ V = fun x => (Real.exp (Real.log V/2):ℂ) *
      evolve v (U κ q) κ g (Real.log V,x) :=
  funext fun x => history_unique hv hg hp hi (x := (V,x)) hV

theorem slice_edge (hv : v ≠ 0) (hg : ContDiff ℝ 2 g) (he : RightEdge g B)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) :
    RightEdge (slice Ψ V) (B + |v*Real.log V|) := by
  rw [slice_data hv hg hp hi hV]
  exact edge_mul (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (evolution_rightEdge v (U_c1 κ q) hg he (Complex.I * (κ:ℂ) - 1/2) (Real.log V))

theorem slice_regular (hv : v ≠ 0) (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) :
    Continuous (slice Ψ V) ∧ HasCompactSupport (slice Ψ V) := by
  rw [slice_data hv hg hp hi hV]
  have h := (evolve_selected hv (U_c1 κ q) κ hg sg).1
  exact ⟨continuous_const.mul (h.smooth.continuous.comp (continuous_const.prodMk continuous_id)),
    HasCompactSupport.mul_left (f := fun _ => (Real.exp (Real.log V/2):ℂ)) (h.support.compact _)⟩

theorem elapsed_eq (hv : v ≠ 0) (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g)
    (hne : g ≠ 0) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) :
    elapsed v (tail g) (tail (slice Ψ V)) = |Real.log V| := by
  have he := RightEdge.of_compact sg hne
  obtain ⟨hc,hs⟩ := slice_regular hv hg sg hp hi hV
  rw [elapsed, tail_edge hc hs (slice_edge hv hg he hp hi hV), tail_edge hg.continuous sg he,
    add_sub_cancel_left, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hv)]

theorem elapsed_branches (hv : v ≠ 0) (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g)
    (hne : g ≠ 0) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) (hW : 0 < W)
    (het : endpoint (tail (slice Ψ V)) = endpoint (tail (slice Ψ W))) :
    V = W ∨ V = W⁻¹ := by
  have h : |Real.log V| = |Real.log W| := by
    rw [← elapsed_eq hv hg sg hne hp hi hV, ← elapsed_eq hv hg sg hne hp hi hW,
      elapsed, elapsed, het]
  rcases abs_eq_abs.mp h with e | e
  · exact Or.inl (Real.log_injOn_pos hV hW e)
  · rw [← Real.log_inv] at e
    exact Or.inr (Real.log_injOn_pos hV (inv_pos.mpr hW) e)

theorem tensor_clock {M : ℝ} (hm : 0 < M) (c : ℝ) (k : ℕ)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0) :
    ∃ Ψ, Physical (speed M) (M*c) (coupling M k) Ψ ∧ Starts (M*c) g Ψ ∧
      ∀ V : ℝ, 0 < V → elapsed (speed M) (tail g) (tail (slice Ψ V)) = |Real.log V| := by
  obtain ⟨Ψ,hp,hi,_⟩ := physical_tensor hm c k hg
  exact ⟨Ψ,hp,hi,fun _ hV => elapsed_eq (speed_pos hm).ne' hg sg hne hp hi hV⟩

#print axioms slice_edge
#print axioms slice_regular
#print axioms elapsed_eq
#print axioms elapsed_branches
#print axioms tensor_clock
end ADM.Cone.Volume
