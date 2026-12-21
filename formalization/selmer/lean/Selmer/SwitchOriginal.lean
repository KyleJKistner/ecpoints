import Selmer.SwitchIdentification
import Selmer.KummerActionSwitch

/-!
# Reading the coefficient on the original decomposition images

The local groups for the cochains are the source groups. The tests
for inertia and the residual representation are on the original
finite images. Only the intermediate computation uses the joint image.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch
open KummerAction LocalQuotient Frobenius Boundary CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Matrix
open scoped Selmer.Pairing

variable {k : Type} {F R Γ Λ S W V ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S}
  {N : Λ → Filter Λ}

/-- The absolute-to-finite localization square before adjoining
the unramified readings. -/
structure Sources (k : Type) [Field k] (A : Sites Γ S) (N : Λ → Filter Λ) where
  source : ∀ v, Source k (A.D v) (A.inertia v) (A.fr v)
  loc : ∀ v, (source v).D →* Λ
  π : Λ →* Γ
  onto : Function.Surjective π
  gl : Primitive.LC₁ N π
  square : ∀ v g, π (loc v g) = A.loc v ((source v).π g)

namespace Sources
variable (X : Sources k A N)

def full : Sites Λ S where
  D v := (X.source v).D
  grp v := inferInstanceAs (Group (X.source v).D)
  loc := X.loc
  fr v := (X.source v).fr
  inertia v := (X.source v).inertia
  q₀ := A.q₀
  q₁ := A.q₁
  distinct := A.distinct

abbrev O (v : S) : X.full.D v → Filter (X.full.D v) := (X.source v).N

def joint : Square X.full (sites A X.source) where
  π := X.π
  r v := (X.source v).q
  loc := X.square

theorem ll (v : S) : Primitive.LC₁ (X.O v) (X.joint.r v) := (X.source v).lc_q

variable [CommRing R] [StarRing R] [Algebra k R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {old : Finset S} [DecidableEq S]
  {B : KummerAction.Places D L A old} (M : MarkedRoots B)
  (eqχ : c.χ = D.cyclo L (algebraMap k R))
  [StarRing k] [TrivialStar k] [AddCommGroup V] [Module k V]
  {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V}
  (r : Residual A old c V) (fix : M.fixed) [Finite W]

abbrev record := M.record X.source (RingHom.id k) eqχ r fix

def target (B : KummerAction.Places D L A old)
    (eqχ : c.χ = D.cyclo L (algebraMap k R)) (odd : (2 : k) ≠ 0) : Matrix ι ι R :=
  let half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  let b := (B.family.kummer (algebraMap k R) eqχ).prepare c
    (fun v => c.primitive (A.σ v)) (show (JetRing.half k R).fst + (JetRing.half k R).fst = 1 from half)
  (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ


variable [Fintype S] [FiniteDimensional k R] [Finite R] [Finite k]
  [Module.Free R W] [Module.Finite R W] [Fintype ι] [DecidableEq ι]
  (red : JetReduction c X.π f₀ L₀)
  (same : red.p = r.ρ)
  {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full ((Jet.L c (X.record M eqχ r fix).dir).comp X.π) N X.O}
  (G : Diagram X.full L₀ N X.O)
  (u : S → ι → W)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp X.π) f₀ ((D.χ L).comp X.π) E G)
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
  (pos : E.AtFixed (s := X.joint) u old)
  (inv : (X.record M eqχ r fix).Invariants X.joint T)
  {ιloc : Type*} [Fintype ιloc]

def prepared : Prepared (X.record M eqχ r fix) X.joint T E
    ((X.record M eqχ r fix).correction u) :=
  build red G u charts units (M.oldResidual X.source (RingHom.id k) eqχ r fix
    (s := X.joint) red same) X.gl X.ll pos inv


set_option maxHeartbeats 2000000 in
theorem identify
    (odd : (2 : k) ≠ 0)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (frame : Half X.full L₀ X.O (plus G) ιloc)
    (tateDual : LocalDuality X.full L₀ X.O f₀ T.base)
    (pt : CompactDuality X.full L₀ N X.O f₀ T.base)
    (globalDual : GlobalDuality X.full L₀ N X.O f₀ T.base)
    (basis : GlobalBasis G (globalColumns (s := X.joint) red))
    (cd : charts.residualTail.FieldCD)
    (surj : Function.Surjective (ContinuousTail.restrictionH2 G)) :
    let J := X.prepared M eqχ r fix red same G u charts units pos inv
    letI := JetRing.maximal_alg red.ρ
    Identified (JetRing.m red.ρ.toRingHom) (JetRing.half k R)
      E.differential₀ E.differential₁ charts.tail.g charts.tail.d J.columns
      J.data.cups (target B eqχ odd) := by
  let J := X.prepared M eqχ r fix red same G u charts units pos inv
  have eq : J.matrix (JetRing.half_spec R odd) = target B eqχ odd :=
    M.matrix X.source (RingHom.id k) eqχ r fix (s := X.joint) J _
  rw [← eq]
  exact ActionSwitch.identify (s := X.joint) (P := X.record M eqχ r fix) red G u
    charts units (M.oldResidual X.source (RingHom.id k) eqχ r fix (s := X.joint) red same)
    X.gl X.ll pos inv odd X.onto nondeg frame tateDual pt globalDual basis cd surj

end Sources
end Selmer.ActionSwitch
#print axioms Selmer.ActionSwitch.Sources.identify

