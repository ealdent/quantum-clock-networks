import AntisymRead
import AntisymRecovery

/-! # Operational metric separation at an arbitrary finite scale -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def sample (H : R → Op) (t : ℝ) (z : Q) (s f a : R) : ℂ :=
  ((ex (4/3*t) • calibrated H 1 s f 1 a) seed).val z

theorem calibrated_normalized (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    ex (4/3*t) • calibrated (scaled t u Λ) r s f n a =
      mult (metricProbe r s f (n*a)) := by
  rw [calibrated_eq,smul_smul,ex_add,show 4/3*t + -4/3*t = 0 by ring,ex_zero,one_smul]

theorem normalized_at (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f n a : R) (p : Wave) (z : Q) :
    ((ex (4/3*t) • calibrated (scaled t u Λ) r s f n a) p).val z =
      (avg (n*a * raw z r s f):ℂ) * p.val z := by
  rw [calibrated_normalized,mult_apply]
  change (avg (region.read z (metricProbe r s f (n*a))):ℂ) * p.val z = _
  rw [read_probe]

theorem sample_eq (t : ℝ) (u : Interaction) (Λ : ℝ) (z : Q) (s f a : R) :
    sample (scaled t u Λ) t z s f a = (avg (a * raw z 1 s f):ℂ) := by
  rw [sample,normalized_at,one_mul,seed_apply,mul_one]

/-- The normalized readings agree for every scalar test exactly when the two
metrics agree. Interactions, scalar profiles and scales may differ. -/
theorem sample_iff (t t' : ℝ) (u u' : Interaction) (Λ Λ' : ℝ) (z y : Q) :
    (∀ s f a, sample (scaled t u Λ) t z s f a =
      sample (scaled t' u' Λ') t' y s f a) ↔ (g z).q = (g y).q := by
  simp only [sample_eq,Complex.ofReal_inj]
  exact ⟨separate,fun h s f a => by rw [depends_on_metric h]⟩

/-- Including the original scalar readings distinguishes the full configurations. -/
theorem full_separation (t t' : ℝ) (u u' : Interaction) (Λ Λ' : ℝ) {z y : Q}
    (h : ∀ s f a, sample (scaled t u Λ) t z s f a =
      sample (scaled t' u' Λ') t' y s f a)
    (p : ∀ f, (atom (probe f)).val z = (atom (probe f)).val y) : z = y := by
  have hq := (sample_iff _ _ _ _ _ _ _ _).mp h
  have he : fixed z (phi y) = y := fixed_eq hq
  have hs : sigma z = sigma y := (fixed_sigma z (phi y)).symm.trans (congrArg sigma he)
  have hp : sigma z * phi z = sigma y * phi y := by
    apply detect_field
    intro f
    have e := p f
    rw [atom_apply,atom_apply,Complex.ofReal_inj] at e
    change avg (region.read z (probe f)) = avg (region.read y (probe f)) at e
    simpa only [probe,Weight.smearedHalf,map_mul,Region.read_const,read_scalar,
      mul_assoc,sigma] using e
  rw [← hs] at hp
  have eq := congrArg (nu z * ·) hp
  dsimp only at eq
  rw [← mul_assoc,← mul_assoc,nu_sigma,one_mul,one_mul] at eq
  apply Subtype.ext
  rw [← data_eq z,← data_eq y,hq,eq]

/-- At each configuration one fixed triple witnesses an exact nonzero
coefficient at the stated exponent, uniformly in the other model choices. -/
theorem sharp (z : Q) :
    ∃ s f a, ∃ y : ℂ, y ≠ 0 ∧ ∀ t u Λ,
      sample (scaled t u Λ) t z s f a = y := by
  obtain ⟨s,f,a,h⟩ := nonzero_read z
  exact ⟨s,f,a,_,Complex.ofReal_ne_zero.mpr h,fun t u Λ => sample_eq t u Λ z s f a⟩

#print axioms normalized_at
#print axioms sample_iff
#print axioms full_separation
#print axioms sharp
end ADM.Quantum.Response.Antisym
