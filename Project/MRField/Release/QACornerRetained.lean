import MRField.Release.QACornerGlobal
import MRField.Release.QACornerOldSupport
import MRField.Release.QACornerOldSites

/-! All coefficients of the old primitive, from the old face alone. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
namespace QACorner.Levels
open Finset MRField.Arch MRChecks MRChecks.Cochains MRChecks.Expansion
open OAI.NumberTheory.Transcendence Arith Arith.Local ECPoints.Global
open Filter Topology
variable {k : Type} [Field k] [NumberField k]
variable {ι R U U' V W T T' : Type} [DecidableEq ι] [CommRing R] 
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J (SAV.GK k) U} {F' : Facets π z J (SAV.GK k) U'} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction (SAV.GK k) V]
    [AddCommGroup T] [DistribMulAction (SAV.GK k) T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction (SAV.GK k) W]
    [AddCommGroup T'] [DistribMulAction (SAV.GK k) T'] (Y : Levels F' s W T')
    (B : V →+ W →+ ZMod p)
variable [Fact p.Prime] (S : Set (FinPlace (number k)))
local notation "K" => number k
local notation "G" => SAV.GK k

/-- The old list can include fixed sites and either option of each old
direction. Only old vertices are examined. -/
def OldPlaces : Prop :=
  ∀ v : S, X.OldSite Y B (atOld S v) (boundaries (k := k) (pointAt v.val) p)

omit [Fact p.Prime] in
theorem retained (d : X.OldPlaces Y B S) (I : Finset ι) (hi : I ⊆ J) :
    Retained S (X.product Y B I) :=
  fun v => X.old_site Y B _ _ (d v) I hi

variable [DistribMulAction (SAV.GK k) (ZMod p)]

def oldValue (I : Finset ι) := canonical S (X.product Y B I)

structure OldSolution (I : Finset ι) : Prop where
  descent : Descends S (X.oldValue Y B S I)
  continuous : IsLocallyConstant (X.oldValue Y B S I)
  one : X.oldValue Y B S I 1 = 0
  quiet : Quiet S (X.oldValue Y B S I)
  solves : ∀ g t, d1 (X.oldValue Y B S I) g t = X.product Y B I g t

theorem OldSolution.primitive (d : X.OldSolution Y B S J) :
    X.Primitive Y B (X.oldValue Y B S J) := ⟨d.continuous,d.solves⟩

theorem old_solution {s₀ : Set Nat.Primes} (odd : 2 < p)
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (clears : Idele.Clears K s₀) (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s₀)
    (act : ∀ (g : G) (x : ZMod p), g • x = tateLine K p (group k g) * x)
    (eq : Equivariant G B) (opp : ∀ g i, i ∈ J → F'.digit s g i = -F.digit s g i)
    (lx : F.continuous) (ly : F'.continuous)
    (qx : UnramifiedOld S F) (qy : UnramifiedOld S F')
    (d : X.OldPlaces Y B S) (I : Finset ι) (hi : I ⊆ J) : X.OldSolution Y B S I := by
  let ax := X.oldAction
  let ay := Y.oldAction
  obtain ⟨ds,lc,o,q,e⟩ := arithmetic_primitive S away act (entry X.box Y.box B I)
    odd clears larger (X.equivariant Y B eq opp I hi) (crossed X.box) (crossed Y.box)
    (X.old_continuous lx) (Y.old_continuous ly) (quiet_old S X qx) (quiet_old S Y qy)
    (X.retained Y B S d I hi)
  exact ⟨ds,lc,o,q,e⟩

/-- Local constancy as a single polynomial-valued one-cochain. -/
theorem old_polynomial (h : ∀ I ⊆ J, X.OldSolution Y B S I) :
    Descends S (fun g => Poly.pack J (fun I => X.oldValue Y B S I g)) := by
  choose v lv hv using fun I : ↥J.powerset =>
    (h I.val (mem_powerset.mp I.prop)).descent
  let b := fun t => Poly.pack J (fun I => if e : I ∈ J.powerset then v ⟨I,e⟩ t else 0)
  refine ⟨b,(IsLocallyConstant.iff_eventually_eq _).mpr ?_,?_⟩
  · intro t
    filter_upwards [eventually_all.mpr (fun I => (lv I).eventually_eq t)] with u hu
    apply Poly.ext
    intro I hi
    unfold b
    rw [Poly.coeff _ hi,Poly.coeff _ hi,dite_eq_left (mem_powerset.mpr hi),
      dite_eq_left (mem_powerset.mpr hi)]
    exact hu _
  intro g
  apply Poly.ext
  intro I hi
  unfold b
  rw [Poly.coeff _ hi,Poly.coeff _ hi,dite_eq_left (mem_powerset.mpr hi)]
  exact hv _ _

end QACorner.Levels
#print axioms QACorner.Levels.retained
#print axioms QACorner.Levels.old_solution
#print axioms QACorner.Levels.old_polynomial
