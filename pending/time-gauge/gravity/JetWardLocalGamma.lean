import JetWardMomentum

/-! # The Lorentzian kinetic contraction has finite diagonal lapse dependence -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1090000

variable {ι : Type} [DecidableEq ι] {S T U : Finset ι} {a b : (ι → R) → L}

private theorem local_sum {κ : Type} [Fintype κ] {b : (ι → R) → κ → L}
    (h : ∀ k, Local S (fun f => b f k)) : Local S (fun f => ∑ k, b f k) :=
  Local.sum Finset.univ (fun k f => b f k) (fun k _ => h k)

theorem local_kinetic {p : (ι → R) → J → L} (hp : ∀ j, Local S (fun f => p f j))
    (j : J) : Local S (fun f => (kernel 1).act (p f) j) := by
  have e (f : ι → R) : (kernel 1).act (p f) =
      pack (Symbol.A metric (region.constant 1) (unpack (p f))) := rfl
  simp only [e,Symbol.A_eq]
  rcases j with _ | ⟨i,j⟩
  · exact (hp none).mul_left _
  simp only [pack,unpack,Pi.smul_apply,smul_eq_mul,Symbol.K,Pi.sub_apply,both,pair]
  apply Local.mul_left
  apply Local.sub
  · apply local_sum
    intro k
    apply Local.mul_left
    apply local_sum
    intro l
    exact (hp (some (k,l))).mul_left _
  · apply Local.mul_right
    apply Local.mul_left
    apply local_sum
    intro k
    apply local_sum
    intro l
    exact (hp (some (k,l))).mul_left _

theorem local_gamma (ha : Local S a) (hb : Local T b) (hd : Disjoint S T) :
    Local (S ∪ T) (fun f => (normal (Interaction.const 0) 0 1).N (a f) (b f)) := by
  simp only [normal,Region.normal_N,Region.localPair]
  apply local_sum
  intro j
  exact (ha.momenta j).mul (local_kinetic (p := fun f => region.momenta (b f)) hb.momenta j) hd

#print axioms local_kinetic
#print axioms local_gamma
end ADM.Quantum.JetWard
