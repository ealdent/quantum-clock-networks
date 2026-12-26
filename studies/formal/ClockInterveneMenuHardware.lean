import Formal.ClockInterveneMenuProgram

/-! Two local neutral question registers, each initialized by a trusted complementary measurement. Each local detector uses only its own question. The outcome includes both questions and both bits. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
open Decision Decision.Internal
variable [Fintype A] [Fintype B] (H : A → ℝ) (K : B → ℝ)

abbrev Panel (H : A → ℝ) (K : B → ℝ) := Button H × Button K
abbrev Full (H : A → ℝ) (K : B → ℝ) := Panel H K × A × B

def single (p : Button H) : Detector A Bool where
  E := reply (ask p)
  pos := (available p).pos
  full := by
    funext x y
    simp only [sum_apply,Fintype.sum_bool,reply,sgn,Bool.false_eq_true,if_true,if_false]
    ring

def plugged := program (single H)

theorem local_energy :
    Bridge.conserving (fun x => H x.2) (plugged H) :=
  program_fixed (fun p o => lawful (available p) o)

def paired (v : Panel H K) : Detector (A × B) Pair :=
  Bridge.both (H := H) (K := K) ⟨_,_,available v.1,available v.2⟩

def device := program (paired H K)

theorem local_only (p : Button H) (q : Button K) (r s : Bool) (x y : Full H K) :
    (device H K).E ((p,q),r,s) x y =
    (plugged H).E (p,r) (x.1.1,x.2.1) (y.1.1,y.2.1) *
    (plugged K).E (q,s) (x.1.2,x.2.2) (y.1.2,y.2.2) := by
  simp only [device,program,item,paired,Bridge.both,reports,tensor,withProgram,plugged,single,
    Prod.ext_iff]
  split_ifs <;> simp_all

theorem joint_law : Bridge.conserving (fun x => sumLaw H K x.2) (device H K) :=
  program_fixed (fun _ => Bridge.both_fixed _)

def writer := Renew.both (Renew.measure (basisFor (Button H)))
  (Renew.measure (basisFor (Button K)))

theorem neutral : Conserves 0 0 0 (writer H K) := fun _ _ _ _ => by simp

def experiment (S : Table (Full H K)) :=
  (device H K).output (Renew.run (writer H K) S)

def mass : ℝ := (Fintype.card (Panel H K):ℝ)⁻¹

variable [Nonempty A] [Nonempty B]

instance choices (H : A → ℝ) : Nonempty (Button H) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨(a,a),rfl⟩

theorem fresh : Renew.uniform (writer H K) :=
  Renew.two (Renew.sufficient (frameFor _) (flatFor _)) (Renew.sufficient (frameFor _) (flatFor _))

theorem lower : 0 < mass H K := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem legal {S : Table (Full H K)} (s : State S) : Prob (experiment H K S) :=
  (device H K).valid (Renew.state s (Renew.physical (fresh H K)))

theorem law (S : Table (Full H K)) (p : Panel H K) (o : Pair) :
    experiment H K S (p,o) = mass H K * (paired H K p).output (right S) o := by
  rw [experiment,device,see]
  simp only [Detector.output,weight,Renew.every (fresh H K) S p,mass]
  simp only [mul_assoc,← mul_sum,← ofReal_natCast,← ofReal_inv,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero]
end Menu

end ClockNetwork.Intervene.Visibility
