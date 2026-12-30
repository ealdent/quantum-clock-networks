import TorusGravitonCentralMixture
import TorusReadBase

/-! # An interference effect with unrestricted access to the physical Hilbert space -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


open Sample (ev ev_eq)
variable {ι : Type} {l : Filter ι} {x y : ι → Hilbert}

def interference (x y : Hilbert) : End := TorusRead.effect (superpose x y)

def testGap (A : End) (x y : Hilbert) : ℝ :=
  ev (superpose x y) A - (ev x A + ev y A) / 2

theorem superpose_sq (x y : Hilbert) :
    ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 :=
  norm_add_sq (𝕜:=ℂ) x y

theorem interference_ev (x y w : Hilbert) :
    ev w (interference x y) = ‖⟪x+y,w⟫_ℂ‖^2 / ‖x+y‖^2 := by
  rw [ev_eq,interference,TorusRead.expectation,Complex.ofReal_re,TorusRead.probability,
    superpose,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  ring

theorem interference_yes {x y : Hilbert} (h : 0 < ‖x+y‖^2) :
    ev (superpose x y) (interference x y) = 1 := by
  rw [ev_eq,interference,TorusRead.expectation,Complex.ofReal_re,TorusRead.probability,
    inner_self_eq_norm_sq_to_K,superpose_unit h]
  norm_num

/-- Both the ideal and occupation-truncated inputs can use this lemma. -/
theorem interference_limit (hx : Tendsto (fun j => ‖x j‖^2) l (𝓝 1))
    (hy : Tendsto (fun j => ‖y j‖^2) l (𝓝 1))
    (ho : Tendsto (fun j => ⟪x j,y j⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun j => testGap (interference (x j) (y j)) (x j) (y j))
      l (𝓝 (1/2:ℝ)) := by
  have hyx : Tendsto (fun j => ⟪y j,x j⟫_ℂ) l (𝓝 0) := by
    simpa only [Complex.star_def,inner_conj_symm,star_zero,map_zero] using ho.star
  have hs : Tendsto (fun j => ‖x j + y j‖^2) l (𝓝 2) := by
    simp_rw [superpose_sq]
    have hv := (hx.add (((Complex.continuous_re.tendsto _).comp ho).const_mul 2)).add hy
    norm_num at hv
    exact hv
  have hxx : Tendsto (fun j => ⟪x j,x j⟫_ℂ) l (𝓝 1) := by
    simpa only [Function.comp_def,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow,
      Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto _).comp hx
  have hyy : Tendsto (fun j => ⟪y j,y j⟫_ℂ) l (𝓝 1) := by
    simpa only [Function.comp_def,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow,
      Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto _).comp hy
  have hp : Tendsto (fun j => ev (x j) (interference (x j) (y j))) l (𝓝 (1/2:ℝ)) := by
    simp_rw [interference_ev,inner_add_left]
    simpa only [add_zero,norm_one,one_pow] using
      (((hxx.add hyx).norm.pow 2).div hs (by norm_num))
  have hq : Tendsto (fun j => ev (y j) (interference (x j) (y j))) l (𝓝 (1/2:ℝ)) := by
    simp_rw [interference_ev,inner_add_left]
    simpa only [zero_add,norm_one,one_pow] using
      (((ho.add hyy).norm.pow 2).div hs (by norm_num))
  have hh : Tendsto (fun j => ev (superpose (x j) (y j)) (interference (x j) (y j)))
      l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))] with j hj
    exact (interference_yes hj).symm
  have h := hh.sub ((hp.add hq).div_const 2)
  norm_num at h
  exact h

theorem Incoherent.unrestricted (h : Incoherent l x y)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1) :
    (∀ᶠ j in l, let D := interference (x j) (y j)
      IsSelfAdjoint D ∧ D * D = D ∧ ev (superpose (x j) (y j)) D = 1) ∧
    Tendsto (fun j => testGap (interference (x j) (y j)) (x j) (y j))
      l (𝓝 (1/2:ℝ)) := by
  constructor
  · have hs := h.sum_sq (r:=2) ((hx.and hy).mono fun _ he => by norm_num [he.1,he.2])
    filter_upwards [hs.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))] with j hj
    exact ⟨TorusRead.effect_selfAdjoint _,TorusRead.effect_idempotent _ (Central.superpose_unit hj),
      interference_yes hj⟩
  · exact interference_limit
      (tendsto_const_nhds.congr' (hx.mono fun _ he => by simp [he]))
      (tendsto_const_nhds.congr' (hy.mono fun _ he => by simp [he])) h.overlap

#print axioms interference_limit
#print axioms Incoherent.unrestricted

end ADM.Quantum.Osgood.Pair.Central
