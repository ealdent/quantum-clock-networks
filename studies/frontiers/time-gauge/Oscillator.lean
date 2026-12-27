import Frontiers.time_gauge.extensions.GlobalFlow
import Frontiers.time_gauge.extensions.Field

/-! Initial data and linear superposition for the scalar equation.
The complex solution launched at (1,−i) carries unit current. -/
namespace SizeIVP
open Set Metric Filter Topology Complex Never
open scoped NNReal
noncomputable section

def ODE (a : ℝ → ℝ) (f g : ℝ → ℂ) :=
  (∀ s, 1 ≤ s → HasDerivAt f (g s) s) ∧
  ∀ s, 1 ≤ s → HasDerivAt g (-((a s : ℂ) * f s)) s

def slope (a : ℝ → ℝ) (s : ℝ) (x : ℂ × ℂ) : ℂ × ℂ := (x.2,-((a s:ℂ) * x.1))

theorem uniform {a : ℝ → ℝ} (h : ContinuousOn a (Ici 1)) (b : ℝ) (_ : 1 ≤ b) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 1 b, LipschitzWith K (slope a t) := by
  obtain ⟨C,c⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.mono (Icc_subset_Ici_self (a:=1) (b:=b)))
  let K : ℝ≥0 := ⟨max 1 C,le_max_of_le_left zero_le_one⟩
  have k : 1 ≤ (K:ℝ) := le_max_left _ _
  refine ⟨K,?_⟩
  intro t ht
  have d : ‖(a t:ℂ)‖ ≤ (K:ℝ) := by
    rw [norm_real]
    exact (c t ht).trans (le_max_right _ _)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [Prod.norm_def,Prod.norm_def]
  simp only [slope,Prod.fst_sub,Prod.snd_sub,neg_sub_neg,← mul_sub,norm_mul]
  refine max_le ?_ ?_
  · exact (le_max_right _ _).trans
      (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) k)
  · rw [norm_sub_rev]
    exact mul_le_mul d (le_max_left _ _) (norm_nonneg _) K.coe_nonneg

theorem launch {a : ℝ → ℝ} (h : ContinuousOn a (Ici 1)) :
    ∃ f g, ODE a f g ∧ Exact.current f g 1 = 1 := by
  have c (x : ℂ × ℂ) : ContinuousOn (fun s => slope a s x) (Ici 1) :=
    continuousOn_const.prodMk (((continuous_ofReal.comp_continuousOn h).mul continuousOn_const).neg)
  obtain ⟨w,v,d⟩ := half_line (uniform h) c
    (by intro t _; simp [slope]) (1,-I)
  refine ⟨fun s => (w s).1,fun s => (w s).2,⟨?_,?_⟩,?_⟩
  · intro s hs
    exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s (d s hs)
  · intro s hs
    exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s (d s hs)
  · simp [Exact.current,v,RCLike.inner_apply]

def potential (k q E s : ℝ) := (k*s^q)^2 + E

theorem oscillator (k q E : ℝ) :
    ∃ f g, ODE (potential k q E) f g ∧ Exact.current f g 1 = 1 := by
  apply launch
  have a : ContinuousOn (fun s : ℝ => s ^ q) (Ici 1) :=
    continuousOn_id.rpow_const (fun _ h => Or.inl (ne_of_gt (zero_lt_one.trans_le h)))
  exact ((continuousOn_const.mul a).pow 2).add continuousOn_const

variable {a : ℝ → ℝ} {f g y z : ℝ → ℂ}

theorem conjugate (h : ODE a f g) :
    ODE a (fun s => star (f s)) (fun s => star (g s)) := by
  have d (s : ℝ) := conjCLE.toContinuousLinearMap.hasFDerivAt (x:=g s)
  constructor
  · intro s hs
    exact conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (h.1 s hs)
  · intro s hs
    have v := (d s).comp_hasDerivAt s (h.2 s hs)
    change HasDerivAt (fun r => star (g r)) (star (-((a s:ℂ)*f s))) s at v
    simpa only [star_neg,star_mul',star_def,conj_ofReal] using v

theorem combine (h : ODE a f g) (j : ODE a y z) (u v : ℂ) :
    ODE a (fun s => u*f s - v*y s) (fun s => u*g s - v*z s) := by
  refine ⟨fun s hs => ((h.1 s hs).const_mul u).sub ((j.1 s hs).const_mul v),?_⟩
  intro s hs
  convert ((h.2 s hs).const_mul u).sub ((j.2 s hs).const_mul v) using 1
  ring

end
end SizeIVP
