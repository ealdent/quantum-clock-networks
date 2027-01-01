import SliceWaveSharpCone

/-! Real autocorrelation of a compact box on the three-torus, with the zero mode removed. -/
noncomputable section
namespace ADM.Slice.Packet
open Filter Set WaveSharp
open scoped Topology Real ComplexConjugate InnerProductSpace
open LocalAction.Torus (chord chord_gt_iff chord_symm)
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 920000
variable {R : ℝ} {x y : X}

abbrev Mode := {k : Momentum // k ≠ 0}

def term (R : ℝ) (x : X) (k : Momentum) : ℂ := phase (angle k x) * (sizes R k : ℂ)

theorem term_summable (hR : 0 < R) (hu : R ≤ 1) (x : X) : Summable (term R x) := by
  refine Summable.of_norm_bounded (sizes_sum hR hu 3).summable fun k => ?_
  rw [term,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sizes_nonneg R k)]

theorem line_sum (i : Fin 3) (p : Plane)
    (hx : R < |Real.sin (x i/2)|) :
    HasSum (fun n => term R x (WaveSharp.cut i (p,n))) 0 := by
  let b := ∑ j, (p j : ℝ)*x (i.succAbove j)
  have hz := (corr_zero hx).mul_right (phase b * (sizes R p:ℂ))
  rw [zero_mul] at hz
  refine hz.congr_fun fun n => ?_
  have hb : angle (WaveSharp.cut i (p,n)) x = n*x i + b := by
    rw [angle,Fin.sum_univ_succAbove _ i,cut_here]
    simp only [cut_else,b]
  have hs : sizes R (WaveSharp.cut i (p,n)) = weight R n * sizes R p := by
    rw [sizes,Fin.prod_univ_succAbove _ i,cut_here]
    simp only [cut_else,sizes]
  rw [term,hb,hs,phase_add,Complex.ofReal_mul]
  ring

theorem full_zero (hR : 0 < R) (hu : R ≤ 1) (h : R < chord x y) :
    HasSum (term R (x-y)) 0 := by
  obtain ⟨i,hi⟩ := chord_gt_iff.mp h
  have hs := (WaveSharp.cut i).summable_iff.mpr (term_summable hR hu (x-y))
  rw [← (WaveSharp.cut i).hasSum_iff]
  refine hs.hasSum_iff.mpr ?_
  rw [hs.tsum_prod]
  refine (tsum_congr (g:=fun _ : Plane => (0:ℂ)) ?_).trans tsum_zero
  intro p
  exact (line_sum (x:=x-y) i p hi).tsum_eq

theorem real_sum (R : ℝ) (x : X) :
    (((∑' k, term R x k).re : ℝ) : ℂ) = ∑' k, term R x k := by
  apply Complex.conj_eq_iff_re.mp
  rw [Complex.conj_tsum]
  refine (tsum_congr (g:=fun k => term R x (-k)) ?_).trans
    ((Equiv.neg Momentum).tsum_eq (term R x))
  intro k
  simp only [term,map_mul,Complex.conj_ofReal,sizes_neg,angle_neg,phase_neg]

/-- The off-zero covariance kernel. Invalid radii are defined to give zero. -/
def κ (R : ℝ) (x y : X) : ℝ :=
  if 0 < R ∧ R ≤ 1 then (∑' k, term R (y-x) k).re - 1 else 0

theorem outside (hR : 0 < R) (hu : R ≤ 1) (h : R < chord x y) :
    κ R x y = -1 := by
  rw [chord_symm] at h
  rw [κ,if_pos ⟨hR,hu⟩,(full_zero hR hu h).tsum_eq]
  simp

theorem κ_self (hR : 0 < R) (hu : R ≤ 1) (x : X) : κ R x x = (π/R)^3-1 := by
  have he : ∑' k, term R 0 k = (((π/R)^3:ℝ) : ℂ) := by
    rw [← (sizes_sum hR hu 3).tsum_eq,Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    simp [term,angle,phase]
  rw [κ,if_pos ⟨hR,hu⟩,sub_self,he,Complex.ofReal_re]

theorem without_zero {A : Type*} [NormedAddCommGroup A] [CompleteSpace A] {f : Momentum → A} (hf : Summable f) :
    HasSum (fun k : Mode => f k.val) ((∑' k, f k) - f 0) := by
  have he := hf.tsum_subtype_add_tsum_subtype_compl ({0} : Set Momentum)
  have hs : (∑' k : ({0} : Set Momentum), f k.val) = f 0 := by
    refine tsum_eq_single (⟨0,rfl⟩ : ({0} : Set Momentum)) ?_
    intro k hk
    exact (hk (Subtype.ext k.property)).elim
  rw [hs] at he
  refine (hf.subtype {k | k ≠ 0}).hasSum_iff.mpr ?_
  exact eq_sub_of_add_eq' he

theorem κ_sum (hR : 0 < R) (hu : R ≤ 1) (x y : X) :
    HasSum (fun k : Mode => term R (y-x) k.val) (κ R x y:ℂ) := by
  have he : term R (y-x) 0 = 1 := by simp [term,angle,phase,sizes_zero hR hu]
  rw [κ,if_pos ⟨hR,hu⟩,Complex.ofReal_sub,real_sum,Complex.ofReal_one,← he]
  exact without_zero (term_summable hR hu (y-x))

theorem mass_sum (hR : 0 < R) (hu : R ≤ 1) :
    HasSum (fun k : Mode => sizes R k.val) ((π/R)^3-1) := by
  have hs := without_zero (sizes_sum hR hu 3).summable
  rwa [(sizes_sum hR hu 3).tsum_eq,sizes_zero hR hu] at hs

#print axioms outside
#print axioms κ_sum
#print axioms mass_sum
#print axioms κ_self
end ADM.Slice.Packet
