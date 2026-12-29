import HJJetPolynomial

/-! # Different cosmological terms in the same limiting graph

For a single sequence of polynomial inputs the ambiguity is simultaneous
in every lapse, shift, background configuration and fixed derivative list.
No lapse-specific adjustment of the sequence is made.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 970000

private theorem energy_difference {A : Type} [CommRing A] [Algebra ℝ A]
    {C : Chart A} (m : Metric C) (s : State A) (Λ Λ' : ℝ) :
    m.energy s (minimal Λ') = m.energy s (minimal Λ) + (2*(Λ'-Λ)) • m.v := by
  simp only [Metric.energy, Metric.kinetic, minimal, constR, Algebra.smul_def,
    map_mul, map_sub, map_ofNat]
  ring

theorem H_difference (u : Interaction) (Λ Λ' : ℝ) (N : R) (p : Wave) :
    H u Λ' N p = H u Λ N p + (2*((Λ':ℂ)-Λ)) • mult (smearedVolume N) p := by
  have e : (normal u Λ' N).U = (normal u Λ N).U +
      (2*(Λ'-Λ)) • smearedVolume N := by
    simp only [normal, Region.normal_U, potentialDensity, smearedVolume]
    rw [energy_difference metric _ Λ Λ', mul_add, Algebra.smul_def (2*(Λ'-Λ)),
      Algebra.smul_def (2*(Λ'-Λ))]
    ring
  have cast (r : ℝ) (A : Module.End ℂ Wave) : r • A = (r:ℂ) • A := by
    rw [show (r:ℂ) = r • (1:ℂ) by rw [Complex.real_smul, mul_one], smul_one_smul]
  rw [H_base Λ' N, H_base Λ N, e, mult_add, mult_smul, cast, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_ofNat, ← add_assoc, LinearMap.add_apply, LinearMap.smul_apply]

def perturb (δ : ℝ) (p : Wave) (k : ℕ) :=
  p + (16*(δ:ℂ)/3) • probe 1 p k

theorem approaches (δ : ℝ) (p : Wave) : Family (perturb δ p) p := by
  simpa only [smul_zero, add_zero] using
    (Family.fixed p).add ((probe_family 1 p).scale (16*(δ:ℂ)/3))

theorem change_lambda (u : Interaction) (Λ Λ' : ℝ) (N : R) (p : Wave) :
    Family (fun k => H u Λ N (perturb (Λ'-Λ) p k)) (H u Λ' N p) := by
  have h := (Family.fixed (H u Λ N p)).add
    ((all_jets_family u Λ N 1 p).scale (16*((Λ'-Λ:ℝ):ℂ)/3))
  rw [residue, mul_one, smul_smul, Complex.ofReal_sub,
    show 16*((Λ':ℂ)-Λ)/3 * (3/8) = 2*((Λ':ℂ)-Λ) by ring] at h
  rw [H_difference u Λ Λ']
  simp only [perturb, map_add, map_smul, Complex.ofReal_sub] at h ⊢
  exact h

private theorem shift_weight (w : J → L) (a : R) (p : Wave) :
    Family (fun k => mult ((region.shift w).S (tag a k)) p) 0 := by
  let b := (region.shift w).S metric.v
  have e (k : ℕ) : mult ((region.shift w).S (tag a k)) p =
      mult (region.constant (mode k) * (region.constant a * b)) p := by
    apply Subtype.ext
    funext z
    rw [mult_apply, mult_apply]
    have h : region.read z ((region.shift w).S (tag a k)) =
        (a * mode k) * region.read z b := by
      simp only [tag, b, Region.shift, Region.localPair, map_sum, map_mul, Majorized.mom_scale,
        Finset.mul_sum, mul_assoc]
    change (avg (region.read z _):ℂ) * p.val z = (avg (region.read z _):ℂ) * p.val z
    rw [h, map_mul (region.read z), map_mul (region.read z), Region.read_const, Region.read_const,
      mul_comm a (mode _), mul_assoc]
  simp only [e]
  simpa only [Smearing.sine, Complex.ofReal_zero, zero_smul] using
    (Family.fixed p).weight Smearing.sine (region.constant a * b)

theorem unchanged (w : J → L) (δ : ℝ) (p : Wave) :
    Family (fun k => Calculus.D (region.shift w) (perturb δ p k))
      (Calculus.D (region.shift w) p) := by
  let A := Calculus.D (region.shift w)
  have e (b : L) (q : Wave) : A (mult b q) =
      -Complex.I • mult ((region.shift w).S b) q + mult b (A q) := by
    have h := LinearMap.congr_fun (shift_mult (region.shift w) b) q
    rw [br_apply, LinearMap.smul_apply] at h
    exact sub_eq_iff_eq_add.mp h
  have eq (k : ℕ) : A (probe 1 p k) =
      -Complex.I • mult (tag 1 k) (mult ((region.shift w).S (tag 1 k)) p) +
        mult (tag 1 k) (-Complex.I • mult ((region.shift w).S (tag 1 k)) p +
          mult (tag 1 k) (A p)) := by
    rw [probe, e, e]
    rw [show mult ((region.shift w).S (tag 1 k)) (mult (tag 1 k) p) =
       mult (tag 1 k) (mult ((region.shift w).S (tag 1 k)) p) from
       LinearMap.congr_fun (mult_comm _ _) p]
  have h := shift_weight w 1 p
  have h' := ((h.fast 1).scale (-Complex.I)).add
    (((h.scale (-Complex.I)).add ((Family.fixed (A p)).fast 1)).fast 1)
  have h'' := (Family.fixed (A p)).add (h'.scale (16*(δ:ℂ)/3))
  change Family (fun k => A (perturb δ p k)) (A p)
  simp only [perturb, map_add, map_smul, eq]
  simpa only [smul_zero, add_zero, map_add, map_smul] using h''

theorem same_brackets (u : Interaction) (Λ Λ' : ℝ) (N M : R) (X Y : Vec R) (p : Wave) :
    Family (fun k => br (H u Λ N) (H u Λ M) (perturb (Λ'-Λ) p k))
      (br (H u Λ' N) (H u Λ' M) p) ∧
    Family (fun k => br (D X) (H u Λ N) (perturb (Λ'-Λ) p k))
      (br (D X) (H u Λ' N) p) ∧
    Family (fun k => br (D X) (D Y) (perturb (Λ'-Λ) p k))
      (br (D X) (D Y) p) := by
  simp only [br, HH, DH, DD, LinearMap.smul_apply]
  exact ⟨(unchanged _ _ p).scale _, (change_lambda u Λ Λ' _ p).scale _, (unchanged _ _ p).scale _⟩

theorem combined (u : Interaction) (Λ Λ' : ℝ) (p : Wave)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ) :
    ∃ F : ℕ → Wave, JetLimit F p ∧ s.StrongJets F p ∧
      (∀ N, JetLimit (fun k => H u Λ N (F k)) (H u Λ' N p) ∧
        s.StrongJets (fun k => H u Λ N (F k)) (H u Λ' N p)) ∧
      (∀ X, JetLimit (fun k => D X (F k)) (D X p) ∧ s.StrongJets (fun k => D X (F k)) (D X p)) ∧
      (∀ N M, JetLimit (fun k => S N M (F k)) (S N M p) ∧
        s.StrongJets (fun k => S N M (F k)) (S N M p)) := by
  have h {F : ℕ → Wave} {a : Wave} (hf : Family F a) :
      JetLimit F a ∧ s.StrongJets F a := ⟨hf.jetLimit, s.family_jets hf⟩
  exact ⟨perturb (Λ'-Λ) p, (approaches _ _).jetLimit, s.family_jets (approaches _ _),
    fun N => h (change_lambda u Λ Λ' N p), fun _ => h (unchanged _ _ p),
    fun _ _ => h (unchanged _ _ p)⟩

#print axioms H_difference
#print axioms approaches
#print axioms change_lambda
#print axioms unchanged
#print axioms same_brackets
#print axioms combined
end ADM.Quantum.HJ.Oscillation
