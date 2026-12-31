import TorusQuadraticCoreOps

/-! Exact untruncated anti-Wick symbol on the common algebraic core, allowing
arbitrary spatial support. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}

open AntiWick.Infinite (resolution resolution_sq)
variable {m : ℕ}

def reading (s c : ℝ) (i : Site) (t : ℝ) (z : Labels) : ℝ :=
  Pair.form (Pair.gain s c i) t (z (Pair.left i)) (z (Pair.right i))

def bare (s c : ℝ) (A : Finset Site) (t : ℝ) (z : Labels) : ℝ :=
  ∑ i ∈ A, reading s c i t z

def overlap (x y : Space) (z : Labels) : ℂ :=
  conj (analyze AllMode x z) * analyze AllMode y z

theorem overlap_int (x y : Space) : Integrable (overlap x y) (law AllMode) := by
  refine (L2.integrable_inner (𝕜:=ℂ) (analyze AllMode x) (analyze AllMode y)).congr ?_
  exact ae_of_all _ fun _ => RCLike.inner_apply' _ _

private theorem pair_scalar (k t : ℝ) (w y u v : ℂ) :
    (Pair.form k t w y:ℂ) * (conj u * v) =
      (Pair.A k t:ℂ) * (conj (conj w * u) * (conj w * v) + conj (conj y * u) * (conj y * v)) +
      (Pair.B k t:ℂ) * (conj u * (conj (w*y) * v) + conj (conj (w*y) * u) * v) := by
  rw [Pair.form,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.re_eq_add_conj,
    ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.mul_conj]
  simp only [map_mul,starRingEnd_self_apply]
  ring

theorem block_form (s c : ℝ) (i : Site) (t : ℝ) (hx : ParticleCap x m)
    (hy : ParticleCap y n) (hm : m+2 ≤ N) (hn : n+2 ≤ N) :
    Integrable (fun z => (reading s c i t z:ℂ) * overlap x y z) (law AllMode) ∧
    (∫ z, (reading s c i t z:ℂ) * overlap x y z ∂law AllMode) =
      ⟪x,block s c i N t y⟫_ℂ := by
  let l := creation (Pair.left i) N 0
  let r := creation (Pair.right i) N 0
  let a : ℂ := Pair.A (Pair.gain s c i) t
  let b : ℂ := Pair.B (Pair.gain s c i) t
  have hl := overlap_int (l x) (l y)
  have hr := overlap_int (r x) (r y)
  have he := overlap_int x (link i N y)
  have hf := overlap_int (link i N x) y
  have hm₀ : m+0 ≤ N := by omega
  have hn₀ : n+0 ≤ N := by omega
  have hd : (fun z => (reading s c i t z:ℂ) * overlap x y z) =ᵐ[law AllMode]
      fun z => a * (overlap (l x) (l y) z + overlap (r x) (r y) z) +
        b * (overlap x (link i N y) z + overlap (link i N x) y z) := by
    filter_upwards [creation_ae (Pair.left i) hx hm₀,creation_ae (Pair.right i) hx hm₀,
      creation_ae (Pair.left i) hy hn₀,creation_ae (Pair.right i) hy hn₀,
      link_ae i hx hm,link_ae i hy hn] with z hx₁ hx₂ hy₁ hy₂ hx₃ hy₃
    simp only [overlap,reading,l,r,hx₁,hx₂,hy₁,hy₂,hx₃,hy₃]
    exact pair_scalar _ _ _ _ _ _
  have hu := (hl.add'' hr).const_mul a
  have hv := (he.add'' hf).const_mul b
  refine ⟨(hu.add'' hv).congr hd.symm,?_⟩
  rw [integral_congr_ae hd,integral_add hu hv,integral_const_mul,integral_const_mul,
    integral_add hl hr,integral_add he hf]
  simp only [overlap,resolution,block,countPlus,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,inner_add_right,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem core_form (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : ParticleCap x m)
    (hy : ParticleCap y n) (hn : n+2 ≤ N) :
    Integrable (fun z => (bare s c A t z:ℂ) * overlap x y z) (law AllMode) ∧
    (∫ z, (bare s c A t z:ℂ) * overlap x y z ∂law AllMode) =
      ⟪x,core s c A N t y⟫_ℂ := by
  let R := max (m+2) (n+2)
  have ht := fun i => block_form s c i t hx hy
    (show m+2 ≤ R from le_max_left _ _) (le_max_right _ _)
  simp only [bare,Complex.ofReal_sum,Finset.sum_mul]
  refine ⟨integrable_finset_sum _ fun i _ => (ht i).1,?_⟩
  rw [core_stable s c A t hy hn,
    ← core_stable s c A t hy (show n+2 ≤ R from le_max_right _ _),
    core,ContinuousLinearMap.sum_apply,inner_sum,integral_finset_sum _ fun i _ => (ht i).1]
  exact Finset.sum_congr rfl fun i _ => (ht i).2

#print axioms block_form
#print axioms core_form
end ADM.Quantum.Osgood.Quadratic
