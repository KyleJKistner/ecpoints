import Bridge.ProcyclicPowerRealization

/-!
# The geometric model realizes itself

The comparison is the identity on the variety and has the original
deck isomorphism. Its compatible dual module is the constructed one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 220000

namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup KummerPreimage
open ECPoints.Global.CyclotomicVariety
open scoped MonObj Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))}
local notation "Qb" => AlgebraicClosure ℚ
local notation "Z₀" => ZMod (p.val ^ (k+1))
local notation "T" => SAV.Selmer.QpZp p.val

namespace Model

variable (D : Model E p k α)
  (H : AddSubgroup (ZMod (p.val ^ (k+1)) → (ECPoints.Curve.variety E).Point (AlgebraicClosure ℚ)))
  (hH : ∀ x, x ∈ H ↔ Residues.traceCondition p k E x)
local notation "X" => D.variety
local notation "R₀" => D.selfRealization H hH

def selfRealization (hH : ∀ x, x ∈ H ↔ Residues.traceCondition p k E x) :
    Realization D (X) H (Residues.geom D H hH) where
  trace := hH
  map := 𝟙 _
  agrees x := congrArg (Residues.geom D H hH)
    (congrArg Additive.ofMul (Category.comp_id (Additive.toMul x)))

theorem self_deck : (R₀).deck = D.deck := by
  apply Iso.ext
  have h := (R₀).forward
  change (R₀).deck.hom ≫ 𝟙 _ = 𝟙 _ ≫ D.deck.hom at h
  rwa [Category.comp_id,Category.id_comp] at h

theorem self_selmer (x : D.variety.SelInf ℚ p.val) : (R₀).selmerEquiv x = x :=
  Push.limit_id D.variety ℚ p.val x


variable (K : Coef.Model p.val (p.val ^ (k+1))) (odd : 3 ≤ p.val)

theorem self_root (v : D.variety.SelInf ℚ p.val →+ T) (x : D.variety.SelInf ℚ p.val) :
    letI := D.dualModule K odd
    (K.C.u • v) x = v (Push.limit (X) (X) (R₀).deck.inv ℚ p.val x) := by
  let := D.dualModule K odd
  rw [D.dual_root K odd,Push.limit_congr _ _ _ _ _ D.deck.inv
    (congrArg Iso.inv (D.self_deck H hH))]
  rfl

theorem self_compatible : (R₀).Compatible K (D.dualModule K odd) :=
  D.self_root H hH K odd

theorem self_canonical : (R₀).canonical K odd = D.dualModule K odd :=
  ((R₀).unique K odd _ (D.self_compatible H hH K odd)).symm

end Model

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.Model.selfRealization
#print axioms ECPoints.Global.RelativeVariety.Model.self_deck
#print axioms ECPoints.Global.RelativeVariety.Model.self_selmer
#print axioms ECPoints.Global.RelativeVariety.Model.self_root
#print axioms ECPoints.Global.RelativeVariety.Model.self_compatible
#print axioms ECPoints.Global.RelativeVariety.Model.self_canonical
