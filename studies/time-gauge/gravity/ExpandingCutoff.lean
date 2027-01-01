import ExpandingTaylor

/-! # Finite constraint words act on one and the same sequence of Taylor cutoffs -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology
namespace Taylor

variable (F : Phase) (A : Op) (p : Wave)

theorem more (k : ℕ) : cutoff F p (k+1) = cutoff F p k + term F p k := by
  rw [cutoff,cutoff,Finset.sum_range_succ]

theorem through (h : br (br (br A F.op) F.op) F.op = 0) (n : ℕ) :
    A (cutoff F p (n+2)) =
      cutoff F (A p) (n+2) + cutoff F (br A F.op p) (n+1) +
      (1/2:ℂ) • cutoff F (br (br A F.op) F.op p) n := by
  induction n with
  | zero =>
    simp only [cutoff,term,VolumeSeries.coeff,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,pow_zero,
      Module.End.one_apply,one_smul,pow_one,map_add,smul_zero,add_zero,br_apply]
    abel
  | succ n ih =>
    rw [more F p (n+2),map_add,ih,term_expand F A p h n,more F (A p) (n+2),
      more F (br A F.op p) (n+1),more F (br (br A F.op) F.op p) n,smul_add]
    abel

def Graph (F : Phase) (A B : Op) : Prop :=
  ∀ p z, Tendsto (fun k => (A (cutoff F p k)).val z) atTop
    (𝓝 (Complex.exp (F.value z) * (B p).val z))

theorem Graph.unit (F : Phase) : Graph F 1 1 := fun p z => limit F p z

variable {F} {L M : Op}

theorem Graph.append (g : Graph F L M) (h : br (br (br A F.op) F.op) F.op = 0) :
    Graph F (L*A) (M*transform F.op A) := by
  intro p z
  have u := (g (A p) z).comp (tendsto_add_atTop_nat 2)
  have v := (g (br A F.op p) z).comp (tendsto_add_atTop_nat 1)
  have w := g (br (br A F.op) F.op p) z
  have a := (u.add v).add (w.const_mul (1/2))
  apply (tendsto_add_atTop_iff_nat 2).mp
  simp only [Module.End.mul_apply,through F A p h,transform,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Function.comp_def] at a
  convert a using 2
  ring

#print axioms through
#print axioms Graph.unit
#print axioms Graph.append
end Taylor

end ADM.Quantum.Response
