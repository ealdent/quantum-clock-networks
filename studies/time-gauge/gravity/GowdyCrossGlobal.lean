import GowdyCrossExistence
import GowdyCrossGlue
import GowdyCrossEnergy
import GowdyCrossEnergyStability
import GowdyCrossSmooth
import GowdyCrossRecover

/-! # Global two-polarization wave evolution from periodic C² × C¹ data -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}

theorem unique : Uniqueness := uniqueness stability

theorem exists_continuous (hs : 0 < s) {f : Profile} (hf : Initial f) :
    ∃ u : Bundle, Global u ∧ Starts u s f :=
  global_exists localExists unique (fun hu => hu.bound) hs hf

theorem exists_smooth (hs : 0 < s) {f : Profile}
    (hf : Initial f) (h1 : ∀ i, ContDiff ℝ 1 (f i)) :
    ∃ u : Bundle, Global u ∧ Starts u s f ∧ ∀ i, Smooth1 (u i) := by
  obtain ⟨u,hu,hi⟩ := exists_continuous hs hf
  exact ⟨u,hu,hi,global_smooth linearExists stability hu hi hs h1 hf⟩

/-- Both field values and their logarithmic time derivatives are free data.
The remaining periodic gravitational constraint is imposed at metric reconstruction. -/
theorem solve {d e : Cauchy.Data} (hs : 0 < s) (hd : d.Circle) (he : e.Circle) :
    ∃ φ ψ, Waves φ ψ ∧ Trace s d e φ ψ ∧
      ∀ φ' ψ', Waves φ' ψ' → Trace s d e φ' ψ' →
        ∀ p : ℝ × ℝ, 0 < p.1 → φ p = φ' p ∧ ψ p = ψ' p := by
  obtain ⟨u,hu,hi,hr⟩ := exists_smooth hs (initial_valid s hd he) (initial_c1 _ _ _)
  obtain ⟨φ,ψ,hw,ht,_⟩ := recover hs hd he hr hu hi
  exact ⟨φ,ψ,hw,ht,fun _ _ k ht' => hw.unique k unique hs ht ht'⟩

#print axioms unique
#print axioms exists_continuous
#print axioms exists_smooth
#print axioms solve

end ADM.Gowdy.Cross.Char
