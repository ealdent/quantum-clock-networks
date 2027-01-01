import TorusMovingScalar
import TorusMovingScalarWind

/-! # One common neighborhood for both estimates, with a tolerance-independent constant -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}


theorem scalar_bounds (u : Atlas s c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ S ∈ 𝓝 (center s),
      (∀ d ∈ S, ∀ z ∈ S, ScalarPair u d z K ε) ∧
      (∀ d ∈ S, ∀ z ∈ S, ∀ d' ∈ S, ∀ z' ∈ S, ScalarSecant u d z d' z' K) := by
  obtain ⟨C,hC,hp⟩ := scalar_near u
  obtain ⟨D,_,hs⟩ := scalar_secant u
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro ε he
  rw [nhds_prod_eq] at hs
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hs
  have ht : ∀ᶠ p in 𝓝 (diagonal s), ScalarPair u p.1 p.2 C ε ∧ p ∈ U ∧ p ∈ V :=
    (hp ε he).and (inter_mem hU hV)
  rw [diagonal,nhds_prod_eq] at ht
  obtain ⟨W,hW,Z,hZ,hWZ⟩ := mem_prod_iff.mp ht
  refine ⟨W ∩ Z, inter_mem hW hZ,?_,?_⟩
  · intro d hd z hz
    exact (hWZ (a:=(d,z)) ⟨hd.1,hz.2⟩).1.mono (le_max_left _ _)
  intro d hd z hz d' hd' z' hz'
  have hu := (hWZ (a:=(d,z)) ⟨hd.1,hz.2⟩).2.1
  have hv := (hWZ (a:=(d',z')) ⟨hd'.1,hz'.2⟩).2.2
  exact (hUV (a:=((d,z),(d',z'))) ⟨hu,hv⟩).mono (le_max_right _ _)

#print axioms scalar_bounds
#print axioms wind_secant

end ADM.Quantum.Motion.Moving
