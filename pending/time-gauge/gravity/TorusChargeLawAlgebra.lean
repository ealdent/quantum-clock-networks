import TorusChargeLawProbes
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Real multipliers of the omitted vector separate points -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
open Filter Set TorusSpace Sector
open LatticeCharge (Site)
open TorusAtlas.Clip.Defect
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

theorem Realized.congr {f g : (I → ℝ) → ℂ} (hf : Realized f)
    (he : ∀ q, f q = g q) : Realized g := (funext he) ▸ hf

def algebra : Subalgebra ℝ C(I → ℝ, ℝ) where
  carrier := {g | Realized fun q => (g q : ℂ)}
  add_mem' := by
    intro f g hf hg
    exact (Realized.add hf hg).congr fun q => (Complex.ofReal_add (f q) (g q)).symm
  mul_mem' := by
    intro f g hf hg
    exact (Realized.mul hf hg).congr fun q => (Complex.ofReal_mul (f q) (g q)).symm
  algebraMap_mem' r := Realized.const (r : ℂ)

theorem bounded_of_mem {g : C(I → ℝ, ℝ)} (hg : g ∈ algebra) :
    ∃ C, ∀ q, |g q| ≤ C := by
  obtain ⟨_,C,hC,_⟩ := hg
  exact ⟨C,fun q => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hC q⟩

def realPhase (j : I) (θ : ℝ) (z : ℂ) : C(I → ℝ, ℝ) :=
  ⟨fun q => (exponential θ (q j) * z).re,by unfold exponential; fun_prop⟩

theorem realPhase_mem (j : I) (θ : ℝ) (z : ℂ) : realPhase j θ z ∈ algebra := by
  have hn (x : ℝ) : exponential (-θ) x = conj (exponential θ x) := by
    unfold exponential
    apply congrArg (starRingEnd ℂ)
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      neg_mul,Complex.ofReal_neg,neg_mul,mul_neg]
  have hf := ((Realized.phase j θ).mul (.const z)).add
    ((Realized.phase j (-θ)).mul (.const (conj z)))
  refine (hf.mul (.const ((2 : ℂ)⁻¹))).congr fun q => ?_
  change _ = ((exponential θ (q j) * z).re : ℂ)
  rw [Complex.re_eq_add_conj,map_mul,hn,div_eq_mul_inv]

theorem separates : algebra.SeparatesPoints := by
  intro x y hxy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
  obtain ⟨θ,hθ⟩ := not_forall.mp (mt exponential_separates hj)
  have sep : ∃ z : ℂ, (exponential θ (x j) * z).re ≠ (exponential θ (y j) * z).re := by
    by_contra! he
    apply hθ
    apply Complex.ext
    · simpa only [mul_one] using he 1
    · simpa only [Complex.mul_I_re,neg_inj] using he Complex.I
  obtain ⟨z,hz⟩ := sep
  exact ⟨realPhase j θ z,⟨realPhase j θ z,realPhase_mem j θ z,rfl⟩,hz⟩

theorem approximate (g : C(I → ℝ, ℝ)) {D : Set (I → ℝ)} (hD : IsCompact D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ algebra, ∀ q ∈ D, |f q - g q| < ε := by
  obtain ⟨f,hf,ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    separates g hD he
  exact ⟨f,hf,fun q hq => by simpa only [Real.norm_eq_abs] using ha q hq⟩

#print axioms Realized.congr
#print axioms bounded_of_mem
#print axioms realPhase_mem
#print axioms separates
#print axioms approximate

end ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw
