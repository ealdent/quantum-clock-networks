import LatticeLiftSequence

/-! # The proper-lapse Hamiltonian and full momentum constraint on the truncations

The identities below hold for arbitrary smooth prescribed smearing
fields, including ones outside the finite frequency set. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data charge)

def hamiltonian (h : Tensor R) (c t : ℝ) (P : Tensor R) (hs : Sym P) (N : R) :=
  (g (path h t)).H (initial (path h t) c P hs) (minimal (3*c^2/16)) integral N

def shiftConstraint (h : Tensor R) (c t : ℝ) (P : Tensor R) (hs : Sym P) (X : Vec R) :=
  (g (path h t)).D (initial (path h t) c P hs) integral X

theorem hamiltonian_eq (h : Tensor R) (c t : ℝ) (P : Tensor R) (hs : Sym P) (N : R) :
    hamiltonian h c t P hs N = avg (N * residual h c t P) := by
  rw [hamiltonian,Metric.H,energy_eq]
  rfl

theorem momentum_eq (h : Tensor R) (c t : ℝ) (P : Tensor R) (hs : Sym P) (X : Vec R) :
    shiftConstraint h c t P hs X = avg (dot X (flux (g (path h t)).q P)) :=
  initial_shift _ _ _ _ _

variable {h : Tensor R} {c : ℝ} {n : ℕ} {P : ℝ → Tensor R} {L : Tensor R}

theorem Stage.identities (hp : Stage h c n P L) :
    ∃ F, Taylor h F ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      (g (path h t)).energy (initial (path h t) c (P t) (hp.sym t)) (minimal (3*c^2/16)) =
        t^(n+2) • F t ∧
      (∀ N, hamiltonian h c t (P t) (hp.sym t) N = t^(n+2) * avg (N * F t)) ∧
      (∀ X, shiftConstraint h c t (P t) (hp.sym t) X = t^(n+2) * avg (dot X (flux h L))) := by
  obtain ⟨F,hf,he⟩ := hp.energy
  refine ⟨F,hf,?_⟩
  filter_upwards [he,hp.momentum] with t ht hm
  refine ⟨(energy_eq _ _ _ _ _).trans ht,fun N => ?_,fun X => ?_⟩
  · rw [hamiltonian_eq,ht,mul_smul_comm,map_smul,smul_eq_mul]
  · rw [momentum_eq]
    simp only [dot,hm,mul_smul_comm,← Finset.smul_sum,map_smul,smul_eq_mul]

theorem Taylor.smeared {F : ℝ → R} (hf : Taylor h F) (hh : Transverse h) (N : R) :
    ContinuousAt (fun t => avg (N * F t)) 0 := by
  obtain ⟨G,hg,he⟩ := (hf.split hh).tail
  exact ((Variation.const N).mul (hg.variation he)).average.continuousAt

theorem divided {A B : ℝ → ℝ} (he : ∀ᶠ t in 𝓝 (0:ℝ), A t = t^(n+2) * B t)
    (hb : ContinuousAt B 0) :
    Tendsto (fun t => A t / t^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
  have e : Tendsto (fun t => t * B t) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).mul hb.tendsto
  refine (tendsto_nhdsWithin_of_tendsto_nhds e).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  have hne : t ≠ 0 := hn
  rw [ht,pow_succ _ (n+1)]
  field_simp

def Vanishes (h : Tensor R) (c : ℝ) (n : ℕ) (P : ℝ → Tensor R) (hs : ∀ t, Sym (P t)) : Prop :=
  (∀ N, Tendsto (fun t => hamiltonian h c t (P t) (hs t) N / t^(n+1))
    (𝓝[≠] 0) (𝓝 0)) ∧
  (∀ X, Tendsto (fun t => shiftConstraint h c t (P t) (hs t) X / t^(n+1))
    (𝓝[≠] 0) (𝓝 0))

theorem Stage.vanishes (hp : Stage h c n P L) (hh : Transverse h) :
    Vanishes h c n P hp.sym := by
  obtain ⟨F,hf,he⟩ := hp.identities
  constructor
  · intro N
    exact divided (he.mono fun _ ht => ht.2.1 N) (hf.smeared hh N)
  · intro X
    exact divided (B := fun _ => avg (dot X (flux h L))) (he.mono fun _ ht => ht.2.2 X)
      continuousAt_const

#print axioms Stage.identities
#print axioms Stage.vanishes
end ADM.Quantum.LatticeLift
