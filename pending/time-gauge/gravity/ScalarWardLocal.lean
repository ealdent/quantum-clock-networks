import ScalarWardTangent

/-!
# Off-diagonal vanishing from the commutator tests themselves

The second, third and fourth slots can all be held fixed under suitable
scalar drifts. Hence even the norm test off the support diagonal follows
without a separate HH assumption or any cap.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

def front (A : Scheme E) (n : ℕ) (g h l : R) : R →ₗ[ℝ] E n :=
  (A n).H.flip ((A n).word [g,h,l]) -
    ((A n).H g).comp ((A n).H.flip ((A n).word [h,l]))

theorem front_apply (A : Scheme E) (n : ℕ) (g h l f : R) :
    front A n g h l f = vector A n f g h l := rfl

def patch (A : Scheme E) (g q : R) : TripleNet E := fun n =>
  LinearMap.mk₂ ℝ (fun h l => (front A n g h l).comp (LinearMap.mul ℝ R (q^2)))
    (by intros; ext; simp [front_apply,vector,Stage.word])
    (by intros; ext; simp [front_apply,vector,Stage.word])
    (by intros; ext; simp [front_apply,vector,Stage.word])
    (by intros; ext; simp [front_apply,vector,Stage.word])

theorem patch_apply (A : Scheme E) (g q : R) (n : ℕ) (h l f : R) :
    patch A g q n h l f = vector A n (q^2*f) g h l := rfl

theorem quiet {q g : R} (he : q*g=0) (X : Drift) : q^2 * act X g = 0 := by
  have h : q * act X g + g * act X q = 0 := by
    rw [← show act X (q*g) = q * act X g + g * act X q by
      simp only [act,Derivation.leibniz,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring]
    simp [he,act]
  rw [sq,mul_assoc,eq_neg_of_add_eq_zero_left h,
    show q * -(g*act X q) = -(q*g)*act X q by ring,he,neg_zero,zero_mul]

theorem Ward.off (hw : Ward A) : Off A 2 := by
  intro f g hf w hw'
  obtain ⟨h,l,rfl⟩ := List.length_eq_two.mp hw'
  obtain ⟨q,hf,hg⟩ := cutoff hf
  have ht : TwoSilent (patch A g (q^2)) := by
    intro u v X hu hv i k
    have he : Row (fun n => front A n g u v) (q^2 • X) := by
      intro p z
      have hh := hw.diag (p • q^2 • X) ![z,g,u,v]
      simpa [change_vec,out_vec,act_smul,hu,hv,quiet hg X,front_apply,
        vector,Stage.bracket_apply,Stage.word] using hh
    have hs := he.component k i
    have eq : k*((q^2 • X) i)^2 = (q^2)^2*(k*(X i)^2) := by
      rw [Pi.smul_apply,smul_eq_mul]
      ring
    simpa only [patch_apply,front_apply,eq] using hs
  have hq : q^2*f=f := by rw [sq,mul_assoc,hf,hf]
  simpa only [patch_apply,sq (q^2),mul_assoc,hq,vector] using ht.vanish h l f

theorem Ward.far (hw : Ward A) {f h : R} (hfh : Apart f h) (g k : R) :
    Fades (fun n => vector A n f g h k) := by
  have hh : Fades (fun n => vector A n f h g k) := hw.off f h hfh [g,k] rfl
  simpa only [add_sub_cancel_right] using (hw.swap f g h k).sub hh

#print axioms Ward.off
#print axioms Ward.far
end ADM.Quantum.ScalarWard.Commutator
