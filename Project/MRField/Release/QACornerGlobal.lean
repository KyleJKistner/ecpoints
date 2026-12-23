import MRField.Release.QACornerPrimitive
import MRField.Release.ScoutDigitSite
import MRField.Release.Bridge.ProcyclicGlobal

/-!
# Solving the old cup over the restricted arithmetic quotient

The local hypotheses are witnessed by continuous unit boundaries. The
global arithmetic input is the usual clearing set inside the old support.
The primitive does not depend on any way of filling the missing corner.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7600
namespace QACorner
open MRField.Arch MRChecks.Cochains MRScout MRScout.UnitLocal MRScout.MulBar
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Relative
open Function Filter Topology
variable {k : Type} [Field k] [NumberField k] {p : ℕ}
local notation "G" => SAV.GK k
local notation "K" => number k

section Boundaries
variable {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
local notation "A" => localGal K e

/-- Scalar two-cochains that die in the local unit complex. No local
closedness test is needed to form this subgroup. -/
def boundaries (p : ℕ) : AddSubgroup (A → A → ZMod p) where
  carrier := {x | Site.negligible K e x}
  zero_mem' := by
    refine ⟨fun _ => 1,IsLocallyConstant.const _,?_⟩
    intro g t
    simp only [d,map_one,div_one,mul_one,Pi.zero_apply,AddChar.map_zero_eq_one]
  add_mem' := by
    rintro a b ⟨u,lu,hu⟩ ⟨v,lv,hv⟩
    refine ⟨fun t => u t * v t,lu.mul lv,?_⟩
    intro g t
    rw [d_mul,hu,hv]
    simp only [Pi.add_apply,AddChar.map_add_eq_mul,map_mul]
  neg_mem' := by
    rintro a ⟨u,lu,hu⟩
    refine ⟨fun t => 1 / u t,(IsLocallyConstant.const (1 : (Qpbar ℓ)ˣ)).div lu,?_⟩
    intro g t
    rw [d_div,hu]
    dsimp only [Pi.neg_apply]
    rw [← zero_sub,AddChar.map_sub_eq_div,
      AddChar.map_zero_eq_one,map_div,map_one]
    simp only [d,map_one,div_one,mul_one]

theorem negligible_iff (w : A → A → ZMod p) :
    w ∈ boundaries (k := k) e p ↔ Site.negligible K e w := Iff.rfl

end Boundaries

variable [Fact p.Prime] (S : Set (FinPlace (number k)))
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

abbrev atOld (v : S) : (Procyclic.places S).D v →* G :=
  localMap (k := k) (pointAt v.val)

def Retained (w : G → G → ZMod p) :=
  ∀ v : S, (fun g t => w (atOld S v g) (atOld S v t)) ∈ boundaries (k := k) (pointAt v.val) p

theorem retained_solvable {w : G → G → ZMod p} (hw : Retained S w) :
    LocalSolvable S (Procyclic.places S) (atOld S) (quotientTate S p away) w := by
  intro v
  obtain ⟨t,lt,ht⟩ := hw v
  exact UnitLocal.primitive (pointAt v.val)
    (fun g u => w (atOld S v g) (atOld S v u)) t lt ht

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [DistribMulAction (SAV.GK k) M] [DistribMulAction (SAV.GK k) N]
    [DistribMulAction (SAV.GK k) (ZMod p)]
    (act : ∀ (g : SAV.GK k) (x : ZMod p), g • x = tateLine (number k) p (group k g) * x)
    (B : M →+ N →+ ZMod p) {x : SAV.GK k → M} {y : SAV.GK k → N}

include act away in
theorem arithmetic_primitive {s₀ : Set Nat.Primes} (odd : 2 < p)
    (clears : Idele.Clears K s₀) (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s₀)
    (eq : Equivariant G B) (cx : Crossed x) (cy : Crossed y)
    (lx : IsLocallyConstant x) (ly : IsLocallyConstant y)
    (qx : Quiet S x) (qy : Quiet S y) (local_zero : Retained S (cup B x y)) :
    let b := canonical S (cup B x y)
    Descends S b ∧ IsLocallyConstant b ∧ b 1 = 0 ∧ Quiet S b ∧
      ∀ g t, d1 b g t = cup B x y g t := by
  have h := old_primitive S (Procyclic.places S) (atOld S) (quotientTate S p away)
    (fun v g => localMap_proj S (pointAt v.val) g) act
    (Procyclic.injective_clears S odd away clears larger)
    B eq cx cy lx ly qx qy (retained_solvable S away local_zero)
  have n := normalized S B cx h
  exact ⟨h.1,Descends.lc S h.1,n.1,n.2,h.2⟩

end QACorner
#print axioms QACorner.boundaries
#print axioms QACorner.retained_solvable
#print axioms QACorner.arithmetic_primitive
