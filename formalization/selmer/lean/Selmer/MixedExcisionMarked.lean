import Selmer.SwitchDescent
import Selmer.ScalarRealH3

/-!
# The smaller endpoint supplied by the marked switch

Retain the original global columns as well as the target matrix. All
local corrections, the tail and the presentation are internal witnesses.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch
open DualNumber TrivSqZeroExt ContinuousFibre Boundary Subcomplex
  ScalarRealization Matrix ProjectiveTables
open scoped Selmer.Pairing

section Endpoint
variable {k R V Λ T ι : Type*} [Field k] [CommRing R] [StarRing R]
  [Algebra k R] [FiniteDimensional k R] [AddCommGroup V] [Module R[ε] V]
  [Group Λ] [Fintype T] [Fintype ι] [DecidableEq ι]
  {A : Sites Λ T} {N : Λ → Filter Λ} {O : ∀ a, A.D a → Filter (A.D a)}
  {L : Λ →* Module.End R[ε] V} {ξ : Λ →* k}

/-- A marked small-support result with prescribed global representatives. -/
def Endpoint (K : Diagram A L N O) (f : Translation.Form R[ε] V) (u : Data A ξ N O)
    (m : Ideal R[ε]) [m.IsMaximal] (x : ι → Λ → V) (Z : Matrix ι ι R) : Prop :=
  ∃ (ext : ContinuousTail.Extension K) (h : (ι → R[ε]) →ₗ[R[ε]] K.X)
    (χ : Λ →* R[ε]) (good : ∀ z, (K.pos z).Good f (χ.comp (A.loc z)))
    (kill : Descends A χ (u.dual R) N O)
    (sim : ∀ g a b, f.pair (L g a) (L g b) = χ g * f.pair a b),
    χ = ScalarRealization.Compact.twist R[ε] ξ ∧ (∀ i, (h (Pi.single i 1)).val.1 = x i) ∧
    Identified.{_,_,_,_,_,_,0,0} m (JetRing.half k R) K.differential₀ K.differential₁
      ext.g ext.d h ((K.admissible f χ good).evaluated kill sim K.stable).cups Z

end Endpoint
end Selmer.ActionSwitch

namespace Selmer.ActionSwitch.Sources.Origin
open KummerAction LocalQuotient Frobenius Boundary CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Matrix
open scoped Selmer.Pairing

variable {k : Type} {F R Γ Λ S W V ι Δ S₀ : Type*}
  [Field k] [Group Γ] [Group Λ] [Group Δ] [Field F]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {old : Finset S} {c : Cochain f Γ ι} {X : Sources k A N}
  (Y : Origin X c C χ)
  [Algebra k R] [StarRing k] [TrivialStar k] [AddCommGroup V] [Module k V]
  {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V} (red : JetReduction c X.π f₀ L₀)
  [Finite R] [Finite W] [Finite k] [FiniteDimensional k R] [Module.Free R W] [Module.Finite R W]
  [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  {D : Roots k F} {L : Γ →* (F →+* F)}
  {B : KummerAction.Places D L A old} (M : MarkedRoots B)
  (eqχ : c.χ = D.cyclo L (algebraMap k R))
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
  (res : Residue red old) (lost : Y.Lost)
  (matchAt : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → M.MatchAt v)

variable {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full
    ((Jet.L c (Y.input red M eqχ units res lost matchAt).dir).comp X.π) N X.O}
  (G : Diagram X.full L₀ N X.O)
  (U : Y.LocalLift E old)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp X.π) f₀ ((D.χ L).comp X.π) E G)
  (inv : (Y.input red M eqχ units res lost matchAt).Invariants X.joint T)


open ResidualSplitting

variable {Lbase : Δ →* Module.End k V} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base : Chart.Family red.p (RingHom.ker red.ρ.toRingHom) f χ f₀
    (red.ρ.toMonoidHom.comp χ) C C₀)
  (one : Classes (RingHom.ker red.ρ.toRingHom) C.differential₀ C.differential₁ Y.x.linear)
  (desc : OldContinuous.Descent C₀ G Y.π)


include U inv desc base one in
set_option maxHeartbeats 3200000 in
theorem endpoint_of_descent [∀ v, FiniteDimensional k (HAt X.full L₀ X.O v)]
    (odd : (2 : k) ≠ 0)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (dims : ∀ v, Module.finrank k (HAt X.full L₀ X.O v) ≤
      2 * Module.finrank k (positiveAt G v))
    (dual : ∀ v, PlaceDual (L := L₀) f₀ T v)
    (pt : CompactDuality X.full L₀ N X.O f₀ T.base)
    (globalDual : GlobalDuality X.full L₀ N X.O f₀ T.base)
    (topDual : ContinuousTail.TopDuality G)
    (cd : charts.residualTail.FieldCD) :
    letI := JetRing.maximal_alg red.ρ
    Endpoint E (Jet.form f) T (JetRing.m red.ρ.toRingHom)
      (fun i g => Jet.incl R (Y.x.global (Y.π g) i)) (target B eqχ odd) := by
  letI := JetRing.maximal_alg red.ρ
  let P := Y.input red M eqχ units res lost matchAt
  let J := Y.presentationData red M eqχ units res lost matchAt G U charts inv
  refine ⟨charts.tail,J.columns,(Jet.chi c).comp X.π,J.good,
    Cyclotomic.Pair.descends c P.cyclo X.joint T,
    (fun g => Jet.sim c P.dir (P.marks.real R) (X.π g)),?_,?_,?_⟩
  · ext g
    · change c.χ (X.π g) = algebraMap k R ((D.χ L) (X.π g))
      rw [eqχ]
      rfl
    · rfl
  · intro i
    have e := E.reprs (s := X.joint) (P.correction (Y.u U)) J.contains i
    funext g
    exact (congrArg (fun t : RawFibre.One X.full (Jet.V R W) => t.1 g) e).trans
      (congrArg (Jet.incl R) (Y.global g i))
  · exact Y.identify_of_descent red M eqχ units res lost matchAt G U charts inv
      base one desc odd nondeg dims dual pt globalDual topDual cd

end Selmer.ActionSwitch.Sources.Origin

#print axioms Selmer.ActionSwitch.Sources.Origin.endpoint_of_descent
