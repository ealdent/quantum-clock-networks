import JetWardAtom

/-!
# Connected operators on polynomial waves

An operator is tested by repeated commutation with multiplication by
local atoms, then evaluation on the unit. The property of giving a
single integrated local result survives arbitrary Lie brackets. The
products of two disconnected atoms cancel already at order zero.
-/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 1170000

variable {ι : Type} [DecidableEq ι]
abbrev Ops (ι : Type) := (ι → R) → Module.End ℂ Wave

def join (P Q : Ops ι) : Ops ι := fun f => br (P f) (Q f)
def hit (P : Ops ι) (a : (ι → R) → L) : Ops ι := fun f => br (P f) (mult (a f))

def Contact : ℕ → Finset ι → Ops ι → Prop
  | 0, S, P => AtomLocal S (fun f => P f seed)
  | k+1, S, P => ∀ {T : Finset ι} {a : (ι → R) → L}, Local T a →
      Disjoint S T → Contact k (S ∪ T) (hit P a)

def Connected (S : Finset ι) (P : Ops ι) := ∀ k, Contact k S P

variable {S T U : Finset ι} {P Q : Ops ι} {a : (ι → R) → L}

theorem Connected.seed (h : Connected S P) : AtomLocal S (fun f => P f HJ.seed) := h 0

theorem Connected.hit (h : Connected S P) (ha : Local T a) (hd : Disjoint S T) :
    Connected (S ∪ T) (JetWard.hit P a) := fun k => h (k+1) ha hd

theorem Contact.zero (k : ℕ) (S : Finset ι) : Contact k S (fun _ => 0) := by
  induction k generalizing S with
  | zero =>
    change AtomLocal S (fun _ => (0 : Module.End ℂ Wave) seed)
    exact AtomLocal.zero S
  | succ k ih =>
    intro T a _ _
    rw [show hit (fun _ => 0) a = (fun _ => 0) by
      funext f
      apply LinearMap.ext
      intro p
      rw [hit,br_apply,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
      abel]
    exact ih _

theorem Contact.add {k : ℕ} (hp : Contact k S P) (hq : Contact k S Q) : Contact k S (P+Q) := by
  induction k generalizing S P Q with
  | zero => exact AtomLocal.add hp hq
  | succ k ih =>
    intro T a ha hd
    have e : hit (P+Q) a = hit P a + hit Q a := by
      funext f
      simp only [hit,Pi.add_apply,br,add_mul,mul_add]
      abel
    rw [e]
    exact ih (hp ha hd) (hq ha hd)

omit [DecidableEq ι] in
private theorem jacobi (P Q : Ops ι) (a : (ι → R) → L) :
    hit (join P Q) a = join (hit P a) Q + join P (hit Q a) := by
  funext f
  apply LinearMap.ext
  intro p
  simp only [hit,join,Pi.add_apply,LinearMap.add_apply,br_apply,map_sub]
  abel

private theorem connected_base (hp : Connected S P) (hq : Connected T Q)
    (hd : Disjoint S T) : AtomLocal (S ∪ T) (fun f => join P Q f seed) := by
  obtain ⟨a,ha,ea⟩ := hp.seed
  obtain ⟨b,hb,eb⟩ := hq.seed
  dsimp only at ea eb
  have e := (hp.hit hb hd).seed
  have v := (hq.hit ha hd.symm).seed
  rw [Finset.union_comm] at v
  have k : (fun f => join P Q f seed) =
      (fun f => hit P b f seed - hit Q a f seed) := by
    funext f
    rw [join,br_apply,hit,hit,br_apply,br_apply,mult_seed,mult_seed,ea,eb]
    have r : mult (b f) (atom (a f)) = mult (a f) (atom (b f)) := by
      rw [← mult_seed,← mult_seed]
      exact LinearMap.congr_fun (mult_comm _ _) _
    rw [r]
    abel
  rw [k]
  exact e.sub v

theorem Connected.bracket (hp : Connected S P) (hq : Connected T Q)
    (hd : Disjoint S T) : Connected (S ∪ T) (join P Q) := by
  intro k
  induction k generalizing S T P Q with
  | zero => exact connected_base hp hq hd
  | succ k ih =>
    intro U a ha hu
    obtain ⟨hs,ht⟩ := Finset.disjoint_union_left.mp hu
    have l := ih (hp.hit ha hs) hq (Finset.disjoint_union_left.mpr ⟨hd,ht.symm⟩)
    have r := ih hp (hq.hit ha ht) (Finset.disjoint_union_right.mpr ⟨hd,hs⟩)
    rw [Finset.union_assoc,Finset.union_comm U T] at l
    rw [jacobi,Finset.union_assoc]
    exact Contact.add l r

#print axioms Contact.zero
#print axioms Contact.add
#print axioms Connected.bracket
end ADM.Quantum.JetWard
