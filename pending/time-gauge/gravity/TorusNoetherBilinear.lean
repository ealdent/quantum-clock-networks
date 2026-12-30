import TorusSpacetime

/-! # The full residual charge is a continuous bilinear form -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Noether
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site Data idx angular)
open LatticeAtlas (Sequence coefficient site envelope loss lighter envelope_pos)
open TensorForm (Index)
open TorusMetric
variable {s c : ℝ} {u : Atlas s c} {d v : State} {S : Finset Site}
  {γ : ℝ → State} {τ : ℝ}


open LatticeLift
open LatticeAtlas (synthesis)

def moment (j : I) (x : Coord × Coord) := avg (flux (frame x.1) (frame x.2) j)

def term (j : I) (x p : Coord) (i : Site) :=
  (i.1.val j : ℝ) * angular i (coefficient x.2) (coefficient p.2)

theorem terms (j : I) (x p : Coord) : HasSum (term j x p) (moment j (x,p)) := by
  rw [moment,frame_flux]
  exact (synthesis x.2).charge_sum (synthesis p.2) j

theorem charge_moment (hd : Ball s u.t d) (j : I) :
    u.charge d j = moment j d.2 := by
  rw [Atlas.charge,u.X_eq hd,u.K_eq hd]
  rfl

/-- A single test pair majorizes the absolute series after taking
absolute values. Each input saturates one standing quadrature at all sites. -/
def quad (b : Fin 2) : Coord :=
  (0,BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i : Index => if i.2.2 = b then (1:ℝ) else 0) 1 (fun i => by dsimp only; split <;> simp))

def weight (j : I) (i : Site) :=
  ‖(i.1.val j : ℝ)‖ * (envelope (idx i 0) * envelope (idx i 1))

theorem weight_sum (j : I) : Summable (weight j) := by
  refine ((terms j (quad 0) (quad 1)).summable.norm).congr fun i => ?_
  have e (b k : Fin 2) : (quad b).2 (idx i k) = if k = b then 1 else 0 := rfl
  simp [term,angular,coefficient,e,weight,norm_mul,Real.norm_of_nonneg (envelope_pos _).le]

theorem weight_positive (j : I) (i : Site) : 0 ≤ weight j i :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (envelope_pos _).le (envelope_pos _).le)

theorem term_bound (j : I) (x p : Coord) (i : Site) :
    ‖term j x p i‖ ≤ 2 * weight j i * ‖x‖ * ‖p‖ := by
  have a (y : Coord) (k : Index) : ‖coefficient y.2 k‖ ≤ envelope k * ‖y‖ := by
    rw [coefficient,norm_mul,Real.norm_of_nonneg (envelope_pos _).le]
    exact mul_le_mul_of_nonneg_left ((y.2.norm_coe_le_norm k).trans (norm_snd_le y))
      (envelope_pos _).le
  have h (b e : Fin 2) :
      ‖coefficient x.2 (idx i b) * coefficient p.2 (idx i e)‖ ≤
      (envelope (idx i b) * ‖x‖) * (envelope (idx i e) * ‖p‖) := by
    rw [norm_mul]
    exact mul_le_mul (a x _) (a p _) (norm_nonneg _) (mul_nonneg (envelope_pos _).le (norm_nonneg _))
  rw [term,norm_mul,angular]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (h 0 1) (h 1 0))) (norm_nonneg _))
  unfold weight
  exact le_of_eq (by ring)

theorem moment_bounded (j : I) : IsBoundedBilinearMap ℝ (moment j) where
  add_left x y p := by simp only [moment,map_add,flux_left]
  add_right x p q := by simp only [moment,map_add,flux_right]
  smul_left c x p := by simp only [moment,map_smul,flux_scale_left]
  smul_right c x p := by simp only [moment,map_smul,flux_scale_right]
  bound := by
    have h : 0 ≤ ∑' i, weight j i := tsum_nonneg (weight_positive j)
    refine ⟨2 * (∑' i, weight j i) + 1,by positivity,fun x p => ?_⟩
    rw [← (terms j x p).tsum_eq]
    have e := norm_tsum_le_tsum_norm ((terms j x p).summable.norm)
    refine e.trans (((terms j x p).summable.norm.tsum_le_tsum (term_bound j x p)
      ((((weight_sum j).mul_left 2).mul_right ‖x‖).mul_right ‖p‖)).trans ?_)
    rw [tsum_mul_right,tsum_mul_right,tsum_mul_left]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
      (norm_nonneg _)

theorem derivative (hd : Ball s u.t (γ τ)) (hγ : HasDerivAt γ v τ) (j : I) :
    HasDerivAt (fun t => u.charge (γ t) j)
      (moment j ((γ τ).2.1,v.2.2) + moment j (v.2.1,(γ τ).2.2)) τ := by
  have he := (moment_bounded j).hasFDerivAt (γ τ).2
  have hp : HasDerivAt (fun t => (γ t).2) v.2 τ :=
    (ContinuousLinearMap.snd ℝ ℝ (Coord × Coord)).hasFDerivAt.comp_hasDerivAt τ hγ
  have h := he.comp_hasDerivAt τ hp
  rw [IsBoundedBilinearMap.deriv_apply] at h
  exact h.congr_of_eventuallyEq ((hγ.continuousAt.eventually hd.nhds).mono
    fun t ht => charge_moment ht j)

#print axioms weight_sum
#print axioms moment_bounded
#print axioms derivative

end ADM.Quantum.TorusAtlas.Noether
