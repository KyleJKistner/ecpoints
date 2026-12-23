import MRField.Release.QACornerLayout
import MRField.Release.QACornerEdges
import MRField.Release.QACornerMembership

/-!
# Passing from the proper panel to local data on one side

The output uses only the normalized facets and the chosen pair of
characters. A second copy applies to the inverse family on the dual
scale. The underlying trace towers need not appear in the local proof.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9400
namespace QACorner
open Finset MRField MRField.Orbit MRScout.Lattice
variable {K : Type} [Field K] [NumberField K] {p t : ℕ} [Fact p.Prime]
    {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module (Coeff.O p t) V]
    {z : ι} {J : Finset ι} {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}

structure Profile (A : SAV.AbVar K) (η : Finset ι → SAV.GK K →* Indices p t)
    (hc : IsLocallyConstant (η (insert z J))) (ht : IsLocallyConstant (η ∅))
    (F : Facets (Coeff.pi p t) z J (SAV.GK K) V)
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    (r : Readings (Coeff.pi p t) V E) : Prop where
  continuous : F.continuous
  edges : ∀ g i, i ∈ insert z J → coordinate (η ∅ g / η {i} g) (F.digit (residue p t) g i)
  fixed : ∀ i : Point, J.Nonempty → ConstantAt z J η i →
    F.fixed (Point.map K i) (Kummer.working A (η (insert z J)) hc s r i) ∧
    F.still (residue p t) (Point.map K i) ∧ ∀ g, F.digit (residue p t) (Point.map K i g) z = 0
  varying : ∀ (i : Point) (a : ι), a ∈ insert z J → VariesAt z J η i a →
    F.Options (Point.map K i) a (Kummer.working A (η ∅) ht s r i)
      (Kummer.working A (η (insert z J)) hc s r i) ∧
    ∀ g j, j ∈ insert z J → j ≠ a → F.digit (residue p t) (Point.map K i g) j = 0

variable {A : SAV.AbVar K}
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    {q : Readings (Coeff.pi p t) U (Change.D A p t K)}
    (P : PanelData A F q)
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    (r : Readings (Coeff.pi p t) V E) (complete : r.Complete) (sep : r.Separates)
    {h : ℕ} (d : Facets.Division F (Readings.project q r
      (ramified p t (pointAction A K) (P.char (insert z J)) (P.lc (insert z J)))
      s complete sep) h)

theorem PanelData.profile (edge : P.Edges) :
    Profile A P.char (P.lc (insert z J)) (P.lc ∅) d.facets s r where
  continuous := d.continuous P.continuous
  edges := edge
  fixed i many hs :=
    ⟨P.fixed s r complete sep d i hs,P.stationary (Point.map K i) edge many hs⟩
  varying i a ha hs := ⟨P.options s r complete sep d i (P.char ∅) (P.lc ∅) a hs.lo hs.hi,
    P.change_at (Point.map K i) edge a ha (θ := P.char ∅) hs.lo⟩

end QACorner
#print axioms QACorner.PanelData.profile
