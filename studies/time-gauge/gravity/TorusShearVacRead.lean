import TorusShearVacJets

/-! # Values and Euler derivatives evaluated by absolutely convergent jet sums -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l : Label ι} {o : Phase ι} {f h : Phase ι → ℂ} {t : ℂ}

variable {v u d e : ℂ}

/-- A single Taylor argument t and a single creation label. The sums
encode the continued value and Euler derivative without assuming that
the physical Hamiltonian exists at the continued point. -/
structure Reads (l : Label ι) (o : Phase ι) (t : ℂ) (f : Phase ι → ℂ) (v d : ℂ) : Prop where
  smooth : Smooth f o
  value : HasSum (coef l o t f) v
  euler : HasSum (fun n : ℕ => (n:ℂ)*coef l o t f n) d

theorem Reads.eq (hf : Reads l o t f v d) (hh : Reads l o t h u e)
    (he : f =ᶠ[𝓝 o] h) : v = u ∧ d = e := by
  have hv : ∀ n, coef l o t f n = coef l o t h n := fun n => by rw [coef,coef,raw,raw,jet_congr_at _ he]
  exact ⟨hf.value.unique (hh.value.congr_fun hv),
    hf.euler.unique (hh.euler.congr_fun fun n => congrArg ((n:ℂ)*·) (hv n))⟩

theorem Reads.congr (hf : Reads l o t f v d) (he : h =ᶠ[𝓝 o] f) : Reads l o t h v d := by
  have hv : ∀ n, coef l o t h n = coef l o t f n := fun n => by rw [coef,coef,raw,raw,jet_congr_at _ he]
  exact ⟨(hf.smooth.and he.eventuallyEq_nhds).mono fun _ hx =>
    hx.1.congr_of_eventuallyEq hx.2,
    hf.value.congr_fun hv,hf.euler.congr_fun fun n => congrArg ((n:ℂ)*·) (hv n)⟩

theorem Reads.add (hf : Reads l o t f v d) (hh : Reads l o t h u e) :
    Reads l o t (fun z => f z + h z) (v+u) (d+e) := by
  have hc (n : ℕ) : coef l o t (fun z => f z + h z) n = coef l o t f n + coef l o t h n := by
    rw [coef,coef,coef,raw,raw,raw,jet_add _ hf.smooth.at_point hh.smooth.at_point]
    ring
  exact ⟨hf.smooth.add hh.smooth,(hf.value.add hh.value).congr_fun hc,
    (hf.euler.add hh.euler).congr_fun fun n => by rw [hc,mul_add]⟩

theorem Reads.scale (hf : Reads l o t f v d) (a : ℂ) :
    Reads l o t (fun z => a * f z) (a*v) (a*d) := by
  have hc (n : ℕ) : coef l o t (fun z => a * f z) n = a * coef l o t f n := by
    rw [coef,coef,raw,raw,jet_const_mul _ a hf.smooth.at_point]
    ring
  exact ⟨hf.smooth.mono fun _ h => contDiffAt_const.mul h,(hf.value.mul_left a).congr_fun hc,
    (hf.euler.mul_left a).congr_fun fun n => by rw [hc,mul_left_comm]⟩

theorem Reads.sub (hf : Reads l o t f v d) (hh : Reads l o t h u e) :
    Reads l o t (fun z => f z - h z) (v-u) (d-e) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hh.scale (-1))

private theorem product_sum {a b : ℕ → ℂ} (ha : HasSum a v) (hb : HasSum b u) :
    HasSum (fun n => ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) (v*u) := by
  have h₁ := ha.summable.norm
  have h₂ := hb.summable.norm
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' h₁ ha.summable h₂ hb.summable
  rw [← ha.tsum_eq,← hb.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁ h₂]
  exact hs.hasSum

theorem Reads.mul (hf : Reads l o t f v d) (hh : Reads l o t h u e) :
    Reads l o t (fun z => f z * h z) (v*u) (d*u+v*e) := by
  have hc := coef_mul l t hf.smooth hh.smooth
  refine ⟨hf.smooth.mul hh.smooth,(product_sum hf.value hh.value).congr_fun hc,?_⟩
  apply ((product_sum hf.euler hh.value).add (product_sum hf.value hh.euler)).congr_fun
  intro n
  rw [hc,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  ring

theorem Reads.sq (hf : Reads l o t f v d) :
    Reads l o t (fun z => f z ^ 2) (v^2) (2*v*d) := by
  simpa only [pow_two,show 2*v*d=d*v+v*d by ring] using hf.mul hf

#print axioms Reads.mul
#print axioms Reads.eq

end ADM.Quantum.TorusShearVac
