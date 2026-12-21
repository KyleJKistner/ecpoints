import Selmer.GeoRankSite
import Selmer.GeoRankChart

/-!
# The geometric site at a finite prime

Use the geometric point action, an inclusion preserving the first
kernel, and an additive chart of finite index. The associated site has
rank parameter one precisely at the coefficient prime.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix KummerPreimage KummerControl Primitive
section Chart
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p r : ℕ} (C : Cyclo.Data J k p)
  {Γ : Type*} [Group Γ] {H : Type} [Group H] {N : Γ → Filter Γ}
  {E : Type} [AddCommGroup E] [Module C.order E]
  {geom : Γ →* AddMonoid.End E} {j : H →* Γ} {O : H → Filter H}

structure LocalChart (geom : Γ →* AddMonoid.End E) (j : H →* Γ) (O : H → Filter H)
    (r : ℕ) where
  B : Type
  [group : AddCommGroup B]
  [module : Module C.order B]
  U : H →* AddMonoid.End B
  commute : ∀ g x, U g (C.rootInOrder • x) = C.rootInOrder • U g x
  orbit : ∀ x, LC₁ O (fun g => U g x)
  compact : Wild.Compact O
  divisible : ∀ x : B, ∃ y, p • y = x
  i : E →ₗ[C.order] B
  inj : Function.Injective i
  equiv : ∀ g x, i (geom (j g) x) = U g (i x)
  first : ∀ b, C.uniformInOrder • b = 0 → ∃ a, i a = b
  Z : Type
  [ring : CommRing Z]
  residue : Type
  [field : Field residue]
  [finite : Finite residue]
  prime : Irreducible r
  uni : Uniformizer (r : Z)
  ρ : Z →+* residue
  kill : ρ r = 0
  size : Nat.card residue = r
  L : AddSubgroup (rational U)
  [index : Finite (rational U ⧸ L)]
  chart : L ≃+ (Fin (p-1) → Z)

attribute [instance] LocalChart.group LocalChart.module LocalChart.ring LocalChart.field
  LocalChart.finite LocalChart.index

namespace LocalChart
variable {C} (X : LocalChart C geom j O r)
  (D : C.Geometric geom N Two) (e : (Two → J) ≃ₗ[J] D.T)
  (a : Γ →* Matrix Two Two J)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))

def place : (D.frameAt e a act).Place j X.U O where
  i := X.i.toAddMonoidHom
  inj := X.inj
  equiv := X.equiv
  φ := D.O.isogeny X.B
  surj := C.isogeny_surj D.prime D.size X.divisible
  commute g b := (C.commute_order _ (X.commute g) C.uniformInOrder b).symm
  orbit := X.orbit
  scalar x := (map_smul X.i C.uniformInOrder x).symm
  first := X.first

def lattice (prime : Irreducible p) : PointLattice (rational X.U) p (if r = p then 1 else 0) :=
  PointLattice.ofChart X.L X.chart prime X.prime X.uni X.ρ X.kill X.size

def points : LocalPoints (D.frameAt e a act) j O :=
  LocalPoints.ofLattice C D.prime D.size (X.place D e a act) (fun _ => rfl) X.compact
    (X.lattice D.prime)

theorem ramified : (X.points D e a act).v.localTower.Ramified p :=
  C.rational_ramified D.prime D.size (X.place D e a act).localTower (fun _ => rfl)

end LocalChart
end Chart

section Site
variable {r : ℕ}
open Matrix Normalize Boundary ContinuousFibre
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι p) (d : Γ →* J)

open KummerPreimage
variable [Finite k] {S : Type*} {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : C.Geometric geom N Two) (e : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))

variable (v : S) (X : LocalChart C geom (A.loc v) (O v) r)

abbrev chartDecomposition := latticeDecomposition C a D e act v
  (X.points D e a act) (X.lattice D.prime) (X.ramified D e a act)

open ResidualRows

omit [StarRing k] [TrivialStar k] [NeZero p] in
theorem chartRank : Fintype.card (chartDecomposition C a D e act v X).U =
    (if r = p then 1 else 0) :=
  latticeRank C a D e act v (X.points D e a act) (X.lattice D.prime) (X.ramified D e a act)

omit [StarRing k] [TrivialStar k] [NeZero p] in
theorem chartPositiveRank (res : G.pos v = (chartDecomposition C a D e act v X).positive
      (Tower.Place.localLevel (atResidue C a) (A.loc v))) :
    Module.finrank k (positiveAt G v) =
      Module.finrank k (LinearMap.ker (FibreSubgroup.principal ((action a C.ρ).comp (A.loc v)))) +
      (if r = p then 1 else 0) := by
  unfold positiveAt
  rw [res]
  exact (chartDecomposition C a D e act v X).positiveRank_local
    (X.lattice D.prime) (X.ramified D e a act) (one_lt_irreducible D.prime)
    (Tower.Place.localLevel (atResidue C a) (A.loc v)) C.uniformizer C.pi_zero D.size

omit [StarRing k] [TrivialStar k] [NeZero p] in
theorem chartDimension (res : G.pos v = (chartDecomposition C a D e act v X).positive
      (Tower.Place.localLevel (atResidue C a) (A.loc v)))
    (euler : Module.finrank k (HAt A (action a C.ρ) O v) = 2 *
      (Module.finrank k (LinearMap.ker (FibreSubgroup.principal ((action a C.ρ).comp (A.loc v)))) +
      (if r = p then 1 else 0))) :
    Module.finrank k (HAt A (action a C.ρ) O v) = 2 * Module.finrank k (positiveAt G v) := by
  rw [chartPositiveRank C a G D e act v X res,euler]

variable [IsDomain J] [CharZero J] [WfDvdMonoid J]
set_option maxHeartbeats 4000000 in
def chart_site (fixed : ∀ g, ν (A.loc v g) = 1)
    (s : WeilLocal.Data (X.place D e a act).localTower (form J) (d.comp (A.loc v)))
    (base : Q.base.pos v = (chartDecomposition C a D e act v X).positive
      (Tower.Place.localLevel (atLevel C a ν m) (A.loc v)))
    (res : G.pos v = (chartDecomposition C a D e act v X).positive
      (Tower.Place.localLevel (atResidue C a) (A.loc v))) :
    ComputedSite C hm a ν d Q G D e act v (if r = p then 1 else 0) :=
  geometric_site_rank C hm a ν d Q G D e act v (X.points D e a act)
    (X.lattice D.prime) (X.ramified D e a act) fixed s base res

end Site
end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.LocalChart.place
#print axioms Selmer.SwitchRing.Frame.LocalChart.lattice
#print axioms Selmer.SwitchRing.Frame.LocalChart.points
#print axioms Selmer.SwitchRing.Frame.LocalChart.ramified
#print axioms Selmer.SwitchRing.Frame.chart_site
#print axioms Selmer.SwitchRing.Frame.chartRank
#print axioms Selmer.SwitchRing.Frame.chartPositiveRank
#print axioms Selmer.SwitchRing.Frame.chartDimension
