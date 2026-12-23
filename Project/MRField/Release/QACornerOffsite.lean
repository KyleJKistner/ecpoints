import MRField.Release.QACornerQuiet
import MRField.Release.QACornerHybrid
import MRField.Release.QACornerCalm

/-! # The local comparison off the panel

Each proper integral evaluation vanishes on inertia in its own twist.
Use the saturated outside lattice for the upper problem and deduce the
unramified test on the entire corrected cochain via Region.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
namespace QACorner
open Finset MRField MRField.Arch MRField.Orbit MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] {A : SAV.AbVar K} {p t : ℕ} [Fact p.Prime]
    {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module (Coeff.O p t) V]
    {z : ι} {J : Finset ι} {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {η : Finset ι → SAV.GK K →* Indices p t}
    {hc : IsLocallyConstant (η (insert z J))} {ht : IsLocallyConstant (η ∅)}
    {C : Facets (Coeff.pi p t) z J (SAV.GK K) V}
    {s : Scale (Primary.operator p (Change.D A p t K)) E l}
    {q : Readings (Coeff.pi p t) V E}
    {β : DiscreteAction (SAV.GK K) N}
    (act : Carries s (Primary.action p (Change.model A (η (insert z J)) hc)) β)
    {L : β.stable E}
    {i : Point} {S : Set (FinPlace (number K))} {o e : Point}
local notation "φ" => η (insert z J)
local notation "P" => Kummer.conditionsOn A φ hc S o e s q i

theorem Profile.offsite (pr : Profile A η hc ht C s q)
    (test : OffTest A η C) (sep : q.Separates)
    (ok : Good.sound A p i.1) (off : UnramifiedAt z J η i) (out : ¬ Kummer.Keep S o e i) :
    Projection.Unused i.2 C P := by
  refine ⟨⟨q.saturated (Kummer.projectedHybrid A φ hc S o e s i),fun I hi => ?_⟩,?_⟩
  · exact (Kummer.outside_iff A φ hc S o e i s q out sep).mpr (test i ok off I hi)
  exact fun _ hx => (Kummer.outside_iff A φ hc S o e i s q out sep).mp hx

include act in
theorem Profile.split_away (pr : Profile A η hc ht C s q)
    (ok : Good.sound A p i.1) (off : UnramifiedAt z J η i) :
    Projection.Split i.2 C L :=
  Kummer.outside_split A φ hc (r := i.1) i.2 s act ok
    (fun g hg a ha => pr.quiet off g hg a (mem_insert_of_mem ha))

end QACorner
#print axioms QACorner.Profile.offsite
#print axioms QACorner.Profile.split_away
