import SplitEnergyGrid

/-! # The number probe has exact single brackets with every lattice polynomial -/
noncomputable section
namespace ADM.Split.W
open SplitLimit SplitWick TorusSpace Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {ι κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

private theorem cancel_two (d e : ι → ℂ) (c : ℂ) (hc : c * c = -1)
    (h : ∀ a, e a = c * d a) (w : List ι → A) (m : List ι) :
    SplitWick.contract e (SplitWick.contract e w) m =
      -SplitWick.contract d (SplitWick.contract d w) m := by
  have he (v : List ι → A) (s : List ι) :
      SplitWick.contract e v s = c • SplitWick.contract d v s := by
    simp only [SplitWick.contract,h,mul_smul,slots_smul]
  rw [he,show SplitWick.contract e w = fun r => c • SplitWick.contract d w r from funext (he w),
    contract_smul,smul_smul,hc,neg_one_smul]

private theorem exact_pair_word (F : Family ι A) (q p : ι)
    (h₁ : ∀ a, F.C p a = -Complex.I * F.C q a)
    (h₂ : ∀ a, F.C a p = Complex.I * F.C a q) (m : List ι) :
    (F.W [q,q] + F.W [p,p]) * F.W m - F.W m * (F.W [q,q] + F.W [p,p]) =
      F.single [q,q] m + F.single [p,p] m := by
  rw [add_mul,mul_add,add_sub_add_comm,F.quadratic,F.quadratic,
    cancel_two (F.C q) (F.C p) (-Complex.I) (by rw [neg_mul_neg,Complex.I_mul_I]) h₁,
    cancel_two (flip F.C q) (flip F.C p) Complex.I Complex.I_mul_I h₂]
  abel

variable [DecidableEq κ]

private theorem phase (x : Site n) (i : κ) (a : Addr n κ) :
    (system n κ).C (x,i,true) a = -Complex.I * (system n κ).C (x,i,false) a ∧
    (system n κ).C a (x,i,true) = Complex.I * (system n κ).C a (x,i,false) := by
  rcases a with ⟨y,k,_|_⟩ <;>
    by_cases h : x = y <;> by_cases g : i = k <;>
    simp [system,Grid.C,h,g,Ne.symm,←mul_assoc,Complex.I_mul_I]

private theorem pair_exact (x : Site n) (i : κ) (Q : Chart n κ) :
    Exact (system n κ)
      (expand n (.add (halfSquare (i,false)) (halfSquare (i,true))) x) Q := by
  let F := system n κ
  let q : Addr n κ := (x,i,false)
  let p : Addr n κ := (x,i,true)
  let c := (sample n (half R) x : ℂ)
  let P := expand n (.add (halfSquare (i,false)) (halfSquare (i,true))) x
  have hw : P.wick F = c • (F.W [q,q] + F.W [p,p]) := by
    simp [P,expand,halfSquare,Block.wick,Block.plus,Block.prod,Block.atom,c,q,p,smul_add]
  have ht : first F P Q = ∑ j ∈ Q.terms, (c * (Q.c j:ℂ)) •
      (F.single [q,q] (Q.w j) + F.single [p,p] (Q.w j)) := by
    simp [first,P,expand,halfSquare,Block.plus,Block.prod,Block.atom,c,q,p,smul_add,
      Finset.sum_add_distrib]
  change P.wick F * Q.wick F - Q.wick F * P.wick F = first F P Q
  rw [hw,ht,Block.wick,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←exact_pair_word F q p (fun a => (phase x i a).1) (fun a => (phase x i a).2)]
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_smul,mul_comm (Q.c j:ℂ),smul_sub]

variable [Fintype κ]
theorem number_exact (Q : Chart n κ) :
    Exact (system n κ) (grid n (probeNumber κ)) Q := by
  apply Exact.scale
  apply exact_collect
  intro x _
  unfold probeNumber Expr.total
  induction (univ : Finset κ).toList with
  | nil =>
    simp [expand,sample,Exact,Block.wick,Block.atom,first]
  | cons i l ih => exact (pair_exact x i Q).plus ih

theorem Safe.with_number {t : SplitLimit.Tree κ} (h : Safe t) :
    Safe (.fork t (.leaf (probeNumber κ))) :=
  ⟨h,trivial,fun _ => (number_exact _).symm⟩

theorem number_safe (e : Form κ) :
    Safe (.fork (.leaf e) (.leaf (probeNumber κ))) :=
  ⟨trivial,trivial,fun _ => (number_exact _).symm⟩

theorem number_once (e : Form κ) :
    Wave.Converges (fun j => quantum j (.fork (.leaf e) (.leaf (probeNumber κ))))
      (form (e.bracket (probeNumber κ))) := (number_safe e).inside

#print axioms number_exact
#print axioms Safe.with_number
#print axioms number_safe
#print axioms number_once
end ADM.Split.W
