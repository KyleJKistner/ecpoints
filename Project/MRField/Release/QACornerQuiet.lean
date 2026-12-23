import MRField.Release.QACornerProfile

/-! # Proper evaluations on inertia without comparing Frobenius values -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
namespace QACorner
open Finset MRField MRField.Orbit MRScout.Lattice MRChecks.Interpolation
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] {p t : ℕ} [Fact p.Prime]
    {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module (Coeff.O p t) V]
    {z : ι} {J : Finset ι} {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {η : Finset ι → SAV.GK K →* Indices p t}
local notation "D" => insert z J
local notation "π" => Coeff.pi p t

def UnramifiedAt (z : ι) (J : Finset ι) (η : Finset ι → SAV.GK K →* Indices p t)
    (i : Point) : Prop :=
  ∀ I ⊆ insert z J, ∀ g : Point.group K i, g.val ∈ inertia i.1.val → η I (Point.map K i g) = 1

omit [Fact p.Prime] in
theorem UnramifiedAt.inverse {i : Point} (h : UnramifiedAt z J η i) : UnramifiedAt z J η⁻¹ i :=
  fun I hi g hg => (congrArg Inv.inv (h I hi g hg)).trans inv_one

def OffTest (A : SAV.AbVar K) (η : Finset ι → SAV.GK K →* Indices p t)
    (C : Facets (Coeff.pi p t) z J (SAV.GK K) V) : Prop :=
  ∀ i : Point, Good.sound A p i.1 → UnramifiedAt z J η i →
    ∀ I ⊂ D, ∀ g : Point.group K i, g.val ∈ inertia i.1.val →
      eval π (C.atSite (Point.map K i)) I g = 0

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

theorem PanelData.off_test : OffTest A P.char d.facets := by
  intro i ok off I hi
  have h := P.member s r complete sep d i (P.char I) (P.lc I) hi (fun _ => rfl)
  exact Kummer.inertial A (P.char I) (P.lc I) (r := i.1) i.2 s r sep ok (off I hi.1) _ h

variable {s r} {C : Facets (Coeff.pi p t) z J (SAV.GK K) V}
    {hc : IsLocallyConstant (η (insert z J))} {ht : IsLocallyConstant (η ∅)}

theorem Profile.quiet (pr : Profile A η hc ht C s r)
    {i : Point} (off : UnramifiedAt z J η i)
    (g : Point.group K i) (hg : g.val ∈ inertia i.1.val)
    (a : ι) (ha : a ∈ D) : C.digit (residue p t) (Point.map K i g) a = 0 := by
  apply trivial_coordinate (pr.edges _ a ha)
  rw [off _ (empty_subset _) g hg,off _ (singleton_subset_iff.mpr ha) g hg,div_one]

end QACorner
#print axioms QACorner.UnramifiedAt.inverse
#print axioms QACorner.PanelData.off_test
#print axioms QACorner.Profile.quiet
