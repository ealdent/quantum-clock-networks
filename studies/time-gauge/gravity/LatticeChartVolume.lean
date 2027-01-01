import LatticeChartMetric

/-! # The true positive volume, inverse volume and inverse metric -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)
variable {h : Mat E}

def density (h : Mat E) (t : ℝ) (s : E) := (g (base h t s)).v
def reciprocalV (h : Mat E) (t : ℝ) (s : E) := (g (base h t s)).w

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem density_zero (h : Mat E) : density h 0 = 1 :=
  funext fun s => vol_base (h s)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem reciprocalV_zero (h : Mat E) : reciprocalV h 0 = 1 :=
  funext fun s => inv_base (h s)

theorem Shape.squared (hh : Shape h) : Small (fun t => (density h t)^2-1) := by
  apply hh.det.diff.congr
  filter_upwards [hh.metric] with t ht
  funext s
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.one_apply,density,sq,g_square,ht,
    show ADM.det (affine h 0 s) = 1 by simp [affine,ADM.det,delta]]

theorem Shape.root (hh : Shape h) :
    ∀ᶠ t in 𝓝 (0:ℝ), Cost (density h t-1) (1/4) := by
  filter_upwards [hh.squared (1/4) (by norm_num)] with t ht
  exact cost_sqrt (fun s x => g_positive _ x) ht

theorem Shape.volume (hh : Shape h) : Tame (density h) := by
  have hb : Bounded (fun t s => aux (h s) t) := by
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hh.root] with t ht
    let b : Family E := fun s => aux (h s) t
    have hw : Cost ((1/2:ℝ) • (density h t-1)) (1/4) :=
      (Cost.scale ht _).mono (by norm_num)
    have he : (1+(1/2:ℝ) • (density h t-1))*((2:ℝ) • b) = 1 := by
      funext s
      apply eval_ext
      intro x
      have e := congrArg (eval x) (vol_aux (h s) t)
      change eval x ((1+ density h t s)*b s) = _ at e
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,
        map_add,map_smul,map_sub,map_mul,map_one,smul_eq_mul] at e ⊢
      linarith
    have h2 := Cost.scale (cost_rec hw he) (1/2)
    rw [smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at h2
    exact h2.mono (by norm_num)
  refine ⟨⟨2,by norm_num,?_⟩,(hh.squared.times hb).congr ?_⟩
  · filter_upwards [hh.root] with t ht
    have hl := ht.add Cost.one
    rw [sub_add_cancel] at hl
    exact hl.mono (by norm_num)
  · apply Eventually.of_forall
    intro t
    funext s
    simp only [density_zero,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.one_apply]
    calc
      _ = (1+density h t s)*aux (h s) t*(density h t s-1) := by ring
      _ = _ := by
        rw [show (1+density h t s)*aux (h s) t=1 from vol_aux _ _,one_mul]

theorem Shape.inverse_bound (hh : Shape h) :
    ∀ᶠ t in 𝓝 (0:ℝ), Cost (reciprocalV h t) 2 := by
  filter_upwards [hh.root] with t ht
  apply cost_rec ht
  rw [add_sub_cancel]
  exact funext fun s => vol_inv (h s) t

theorem Shape.inverse (hh : Shape h) : Tame (reciprocalV h) := by
  have hb : Bounded (reciprocalV h) := ⟨2,by norm_num,hh.inverse_bound⟩
  refine ⟨hb,(hh.volume.diff.neg.times hb).congr ?_⟩
  apply Eventually.of_forall
  intro t
  simp only [reciprocalV_zero,density_zero,neg_sub,sub_mul,one_mul]
  rw [show density h t * reciprocalV h t = 1 from funext fun s => vol_inv (h s) t]

theorem Shape.cofactor (hh : Shape h) (i j : I) :
    Tame (fun t s => cof (g (base h t s)).q i j) := by
  have he (a b c d e f k l : I) : Tame (fun t s =>
      (g (base h t s)).q a b * (g (base h t s)).q c d -
      (g (base h t s)).q e f * (g (base h t s)).q k l) :=
    ((hh.q a b).mul (hh.q c d)).sub ((hh.q e f).mul (hh.q k l))
  fin_cases i <;> fin_cases j <;> simp [cof] <;> exact he _ _ _ _ _ _ _ _

theorem Shape.b (hh : Shape h) (i j : I) : Tame (fun t s => (g (base h t s)).b i j) :=
  (hh.inverse.mul hh.inverse).mul (hh.cofactor i j)

#print axioms Shape.volume
#print axioms Shape.inverse
#print axioms Shape.b
end ADM.Quantum.LatticeChart
