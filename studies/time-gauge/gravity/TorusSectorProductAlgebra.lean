import TorusSectorProductResidual
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # A separating algebra with uniform bounds on the projection error -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Real
open Osgood (Probe)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Leakage
open Osgood (BddTwo first_dilate tower_residual)
variable {κ ι : Type} [DecidableEq κ]

/-- A bound on all Fock inputs, linear in the amplitude scale, hence of order √h. -/
def LinearBound (P : Probe κ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, 0 ≤ d → ∀ x : Fock κ,
    ‖(P.dilate d).residual x‖ ≤ d * A * ‖x‖

def plus (P Q : Probe κ) : Probe κ where
  value z := P.value z + Q.value z
  measurable := P.measurable.add Q.measurable
  cap := P.cap + Q.cap
  bounded z := (abs_add_le _ _).trans (add_le_add (P.bounded z) (Q.bounded z))

variable {P Q : Probe κ}

theorem LinearBound.add (hp : LinearBound P) (hq : LinearBound Q) :
    LinearBound (plus P Q) := by
  obtain ⟨A,ha,hp⟩ := hp
  obtain ⟨B,hb,hq⟩ := hq
  refine ⟨A+B,add_nonneg ha hb,fun d hd x => ?_⟩
  rw [mul_add,add_mul]
  exact (sum_le _ (P.dilate d) (Q.dilate d) (fun _ => rfl) x).trans
    (add_le_add (hp d hd x) (hq d hd x))

theorem LinearBound.mul (hp : LinearBound P) (hq : LinearBound Q) :
    LinearBound (P.product Q) := by
  obtain ⟨A,ha,hp⟩ := hp
  obtain ⟨B,hb,hq⟩ := hq
  have cp := (abs_nonneg _).trans (P.bounded 0)
  have cq := (abs_nonneg _).trans (Q.bounded 0)
  refine ⟨P.cap*B+A*Q.cap,by positivity,fun d hd x => ?_⟩
  have hx : ‖(Q.dilate d).op x‖ ≤ Q.cap * ‖x‖ :=
    (Q.dilate d).op.le_of_opNorm_le (Q.dilate d).norm_le x
  refine (product_le (P.dilate d) (Q.dilate d) x).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (hq d hd x) cp)
    ((hp d hd _).trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hd ha)))).trans_eq ?_
  ring

/-- Only finitely many directions are differentiated. Spectator occupations are arbitrary. -/
theorem cylinder [Fintype ι] [DecidableEq ι] {F : Probe ι}
    (hf : BddTwo F) (e : ι ↪ κ) : LinearBound (F.extend e) := by
  let M := ∑ i, (hf.symbol.grad i).cap ^ 2
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt M,Real.sqrt_nonneg _,fun d hd x => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hm]
  exact tower_residual e (fun _ => rfl) (first_dilate hf hd) x

/-- The algebra lives on all labels. Only its approximation target will be compact. -/
def algebra : Subalgebra ℝ C(Labels,ℝ) where
  carrier := {f | ∃ P : Probe AllMode, P.value = f ∧ LinearBound P}
  add_mem' := by
    rintro f g ⟨P,hp,hP⟩ ⟨Q,hq,hQ⟩
    exact ⟨plus P Q,funext fun z => congrArg₂ (· + ·) (congrFun hp z) (congrFun hq z),hP.add hQ⟩
  mul_mem' := by
    rintro f g ⟨P,hp,hP⟩ ⟨Q,hq,hQ⟩
    exact ⟨P.product Q,funext fun z => congrArg₂ (· * ·) (congrFun hp z) (congrFun hq z),hP.mul hQ⟩
  algebraMap_mem' := by
    intro c
    refine ⟨⟨fun _ => c,measurable_const,|c|,fun _ => le_rfl⟩,rfl,0,le_rfl,fun d _ x => ?_⟩
    rw [mul_zero,zero_mul]
    exact constant_le _ c (fun _ => rfl) x

private theorem norm_bound {E H : Type} [TopologicalSpace E] [NormedAddCommGroup H]
    {f : E → H} (hc : Continuous f) (hk : HasCompactSupport f) :
    ∃ c : ℝ, ∀ x, ‖f x‖ ≤ c := by
  obtain ⟨c,h⟩ := hc.norm.bddAbove_range_of_hasCompactSupport (hk.comp_left norm_zero)
  exact ⟨c,fun x => h (mem_range_self x)⟩

theorem compact_probe [Fintype ι] {F : Probe ι} (hs : ContDiff ℝ 2 F.value)
    (hk : HasCompactSupport F.value) : BddTwo F := by
  have h : ContDiff ℝ 2 F.env.val := Complex.ofRealCLM.contDiff.comp hs
  have k : HasCompactSupport F.env.val := hk.comp_left (g:=Complex.ofReal) Complex.ofReal_zero
  have h' : ContDiff ℝ 1 (fderiv ℝ F.env.val) := h.fderiv_right (by norm_num)
  exact ⟨h,norm_bound h'.continuous (k.fderiv ℝ),
    norm_bound (h'.continuous_fderiv le_rfl) ((k.fderiv ℝ).fderiv ℝ)⟩

/-- A single smooth bump on a single differing coordinate separates two labels. -/
theorem separates : algebra.SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let e : Unit ↪ AllMode := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have hne : x ∘ e ≠ y ∘ e := fun hxy => hi (congrFun hxy ())
  obtain ⟨f,hf,hk,hs,hb,hx⟩ := exists_smooth_tsupport_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ∘ e ∈ ({y ∘ e} : Set (Unit → ℂ))ᶜ from hne))
  have hy : f (y ∘ e) = 0 := by
    by_contra h'
    exact hf (subset_tsupport f h') rfl
  let P : Probe Unit := ⟨f,hs.continuous.measurable,1,fun z => by
    obtain ⟨hl,hu⟩ := hb (mem_range_self z)
    rwa [abs_of_nonneg hl]⟩
  have hp : BddTwo P := compact_probe (hs.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hk
  let g : C(Labels,ℝ) := ⟨(P.extend e).value,
    hs.continuous.comp (continuous_pi fun j => continuous_apply (e j))⟩
  refine ⟨g,⟨g,⟨P.extend e,rfl,cylinder hp e⟩,rfl⟩,?_⟩
  change f (x ∘ e) ≠ f (y ∘ e)
  rw [hx,hy]
  exact one_ne_zero

theorem approximate {K : Set Labels} (hk : IsCompact K) {f : Labels → ℝ}
    (hc : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Probe AllMode, Continuous P.value ∧ LinearBound P ∧
      ∀ z ∈ K, |f z - P.value z| < ε := by
  obtain ⟨g,⟨P,hp,hb⟩,hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates ⟨f,hc⟩ hk he
  refine ⟨P,hp.symm ▸ g.continuous,hb,fun z hz => ?_⟩
  rw [hp,abs_sub_comm,← Real.norm_eq_abs]
  exact hg z hz

#print axioms LinearBound.mul
#print axioms cylinder
#print axioms separates
#print axioms approximate
end Leakage

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
