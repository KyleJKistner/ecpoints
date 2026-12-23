import MRField.Release.QACornerDisks

/-! # Good Frobenius on the geometric points of the host variety

The exceptional set is chosen once for the untwisted variety and p.
Allow every lift and every positive residue degree at a remaining prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9400
namespace QACorner.Good
open MRField MRField.Arch MRField.Ambient SAV SAV.Descent MRScout MRScout.Selected
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : AbVar K) (p : ℕ)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "J" => number K
attribute [local instance] PV.cubeLaw

def Fixed (a : SAV.GK K) :=
  {x : P // (pointAction A K).act a x = x ∧ ∃ n : ℕ, p^n • x = 0}

def Frobenius (r : Nat.Primes) : Prop :=
  ∀ (i : qbar →+* Local.Qpbar r.val) (g : Local.localGal J i) {q : ℕ},
    1 < q → Local.IsGeoFrob g.val q → Finite (Fixed A p (localMap (k := K) i g))

theorem eventually_frobenius [Fact p.Prime] :
    ∀ᶠ r : Nat.Primes in Filter.cofinite, sound A p r ∧ Frobenius A p r := by
  letI := baseAlgebra K
  letI := Models.standard
  let j := embedding K
  obtain ⟨X,dx,u,hu⟩ := model A (base j)
  obtain ⟨Y,std,dy,f,hf⟩ := (action A j).via_standard X dx u hu
  haveI := dy.algebraic
  filter_upwards [eventually_sound A p,Y.slack.cofinite] with r ok slack
  refine ⟨ok,?_⟩
  intro i g q hq hg
  obtain ⟨e,he⟩ := exists_match i
  let a := overBase e _ (realized e i K he g)
  have res : cut j a = localMap (k := K) i g := restrict_match e i K he g
  let B := Fixed A p (localMap (k := K) i g)
  let lift (x : B) : Y := f (A.map j x.val)
  refine finite_disks e hg Y ok.2 hq (slack e) (dy a.property) lift
    (fun x y h => Subtype.ext (A.map_injective j (f.injective h))) ?_ ?_ ?_
  · intro x
    have ge : ground j ≤ padAlg e := (le_alg _).trans (alg_le_padAlg _)
    exact (Y.auto_defined_of_le dy ge).mp
      ((Ambient.defined j e A j ((global_image j).trans (alg_le_padAlg e)) x.val).map f hf)
  · intro x
    change (Y.auto dy).act a (f (A.map j x.val)) = _
    rw [← hf,← SAV.Descent.map_act,res]
    exact congrArg (fun y => f (A.map j y)) x.property.1
  · intro x
    obtain ⟨n,hn⟩ := x.property.2
    exact ⟨n,by change p^n • f (A.map j x.val) = 0
                rw [← map_nsmul,← map_nsmul,hn,map_zero,map_zero]⟩

end QACorner.Good
#print axioms QACorner.Good.eventually_frobenius
