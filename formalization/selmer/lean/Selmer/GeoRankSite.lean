import Selmer.FrameSite
import Selmer.GeoRankOrder

/-!
# Computing the rank parameter at a geometric place

A local action of the cyclotomic order and a finite-index additive
lattice suffice. Compactness and this same lattice supply both
finiteness conditions on the local points.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open KummerPreimage KummerControl

theorem one_lt_irreducible {p : ℕ} (hp : Irreducible p) : 1 < p := by
  have hz := hp.ne_zero
  have h1 : p ≠ 1 := fun h => hp.not_isUnit (Nat.isUnit_iff.mpr h)
  omega

namespace LocalPoints
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p l : ℕ} (C : Cyclo.Data J k p) (prime : Irreducible p) (size : Nat.card k = p)
  {Γ : Type*} [Group Γ] {E T B D : Type} [Group D]
  [AddCommGroup E] [AddCommGroup T] [Module J T] [AddCommGroup B] [Module C.order B]
  {L : Γ →* Module.End J T} {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End E}
  {W : Tower C.π L N M} {j : D →* Γ} {O : D → Filter D}
  {U : D →* AddMonoid.End B} (w : W.Place j U O)
  (scalar : ∀ b, w.φ b = C.uniformInOrder • b)
  (comp : Wild.Compact O) (V : PointLattice (rational U) p l)

def ofLattice : LocalPoints W j O where
  B := B
  U := U
  v := w
  torsion := w.localTower.fixedFinite V (C.rational_ramified prime size w.localTower scalar)
    (one_lt_irreducible prime)
  finite b := by
    obtain ⟨s,hs⟩ := comp (fun g => {h | U h b = U g b}) (w.orbit b)
    exact ((s.finite_toSet).image (fun g => U g b)).subset (by
      rintro _ ⟨h,rfl⟩
      obtain ⟨g,hg,eq⟩ := hs h
      exact ⟨g,hg,Eq.symm eq⟩)

end LocalPoints
namespace Frame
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

variable (v : S) (P : LocalPoints (D.frameAt e a act) (A.loc v) (O v))
  {l : ℕ} (V : PointLattice (rational P.U) p l) (ram : P.v.localTower.Ramified p)

abbrev latticeDecomposition :=
  letI := P.v.localTower.finiteFirst V ram (one_lt_irreducible D.prime)
  decomposition C a D e act v P

omit [StarRing k] [TrivialStar k] [NeZero p] in
theorem latticeRank :
    Fintype.card (latticeDecomposition C a D e act v P V ram).U = l :=
  (latticeDecomposition C a D e act v P V ram).freeRank V ram (one_lt_irreducible D.prime)
    ((Index.index_residue C.ρ C.surj C.kernel).trans D.size)

variable [IsDomain J] [CharZero J] [WfDvdMonoid J]
set_option maxHeartbeats 3500000 in
def geometric_site_rank (fixed : ∀ g, ν (A.loc v g) = 1)
    (s : WeilLocal.Data P.v.localTower (form J) (d.comp (A.loc v)))
    (base : Q.base.pos v = (latticeDecomposition C a D e act v P V ram).positive
      (Tower.Place.localLevel (atLevel C a ν m) (A.loc v)))
    (res : G.pos v = (latticeDecomposition C a D e act v P V ram).positive
      (Tower.Place.localLevel (atResidue C a) (A.loc v))) :
    ComputedSite C hm a ν d Q G D e act v l := by
  letI := P.v.localTower.finiteFirst V ram (one_lt_irreducible D.prime)
  exact Eq.mp (congrArg (ComputedSite C hm a ν d Q G D e act v)
      (latticeRank C a D e act v P V ram))
    (geometric_site C hm a ν d Q G D e act v P fixed s base res)

end Frame
end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.LocalPoints.ofLattice
#print axioms Selmer.SwitchRing.Frame.latticeRank
#print axioms Selmer.SwitchRing.Frame.geometric_site_rank
