import TorusQuadraticHom

/-! # Consistency when the chosen finite set changes. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable {A B : Finset Site} {p q : ℝ} {P : End}

theorem agree_launch (w : Window u a) (h : Supported A P)
    (k : Supported B P) (hq : |q| ≤ a) :
    transport s c A 0 q P = transport s c B 0 q P := by
  refine ContinuousLinearMap.ext fun x => ?_
  let ρ : TorusQuantum.Width := ⟨1,zero_lt_one⟩
  have hm : Pair.Matched s (Pair.frame s) := fun _ => rfl
  exact tendsto_nhds_unique (local_tendsto ρ w h _ hm x hq) (local_tendsto ρ w k _ hm x hq)

/-- Adding arbitrarily many spectator pairs changes no physical readout
supported on the original pairs, at either endpoint. -/
theorem agree_subset (w : Window u a) (h : Supported A P)
    (hi : A ⊆ B) (hp : |p| ≤ a) (hq : |q| ≤ a) :
    transport s c A p q P = transport s c B p q P := by
  apply transport_inj s c B 0 p
  have hy := transport_supported w hp hq h
  rw [←agree_launch w hy (hy.mono hi) hp,transport_comp,transport_comp]
  exact agree_launch w h (h.mono hi) hq

theorem agree (w : Window u a) (h : Supported A P)
    (k : Supported B P) (hp : |p| ≤ a) (hq : |q| ≤ a) :
    transport s c A p q P = transport s c B p q P :=
  (agree_subset w h (Finset.subset_union_left (s₁:=A) (s₂:=B)) hp hq).trans
    (agree_subset w k Finset.subset_union_right hp hq).symm
#print axioms agree_launch
#print axioms agree_subset
#print axioms agree

end ADM.Quantum.Osgood.Quadratic
