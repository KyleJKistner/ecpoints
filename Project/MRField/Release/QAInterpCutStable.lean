import MRField.Release.QAInterpPieceCodes
import MRField.Release.QAInterpClosed

/-! The punctured table itself generates a stable lattice. Each
coefficient belongs to a complete proper face with all its identities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 7800
namespace QAInterp.Cut
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Action
open Finset SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M n : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V} {j : Fin l} {J : Finset (Fin l)}
    (T : Cut F u v b ρ x c j J)
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t b
local notation "D" => insert j J
local notation "a" => slope F u v σ
local notation "w" => weight F u v σ ∅

theorem coefficient_eq (B : Finset (Fin l)) (hb : B ⊂ D)
    (g h : GK k) (H : Finset (Fin l)) (hh : H ⊆ B) :
    act π (a g) B.toList (fun I => w g • ρ g (T.raw h I)) H =
      T.raw (g*h) H - T.raw g H := by
  refine exact_coeff π T.reg B (a g) (w g • ρ g) (T.raw h) (T.raw (g*h)) (T.raw g)
    ?_ H hh
  intro S hs
  have proper := Finset.ssubset_of_subset_of_ssubset hs hb
  have e := T.equation g h S proper
  have ns : (j::J.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using T.out,J.nodup_toList⟩
  rw [factor_prod _ _ _ _ ns (by simpa using (Finset.ssubset_iff_subset_ne.mp proper).1)] at e
  rw [factor_prod _ _ _ _ B.nodup_toList (by simpa using hs)]
  exact e

def lattice (n : ℕ) : Submodule (Coeff.O p t) V :=
  MRChecks.Stable.lattice π (fun B : {B : Finset (Fin l) // B ⊂ D} => B.val) (fun _ => T.raw) n

theorem identity (n : ℕ) :
    MRChecks.Stable.Identity π ρ (fun B : {B : Finset (Fin l) // B ⊂ D} => B.val)
      (fun _ => T.raw) n := by
  intro B g h
  refine ⟨w g,a g,(Group.isUnit _).map (scalar p t),fun i _ => ?_,?_⟩
  · rw [slope,digit_eq]
    exact (Group.isUnit _).map (scalar p t)
  intro H hh
  rw [T.coefficient_eq B.val B.prop g h H hh,sub_self]
  exact Submodule.zero_mem _

theorem stable (n : ℕ) (g : GK k) : ∀ z ∈ T.lattice n, ρ g z ∈ T.lattice n :=
  MRChecks.Stable.invariant π ρ _ _ n (T.identity n) g

theorem contains (n : ℕ) (g : GK k) (H : Finset (Fin l)) (hh : H ⊂ D) :
    T.raw g H ∈ T.lattice n := by
  unfold lattice MRChecks.Stable.lattice
  apply Submodule.mem_sup_left
  exact Submodule.subset_span ⟨⟨H,hh⟩,g,H,Finset.Subset.refl _,rfl⟩

theorem inside (n : ℕ) : multiples π n V ≤ T.lattice n := le_sup_right

theorem depth (n e : ℕ)
    (orbit : ∀ z ∉ multiples π 2 V,
      multiples π e V ≤ Submodule.span (Coeff.O p t) (Set.range fun g => ρ g z))
    (primitive : ∃ g, T.raw g ∅ ∉ multiples π 2 V) :
    multiples π e V ≤ T.lattice n := by
  obtain ⟨g,hg⟩ := primitive
  have sub : (∅ : Finset (Fin l)) ⊂ D :=
    Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,(insert_ne_empty _ _).symm⟩
  exact MRChecks.Stable.depth π ρ _ _ n (T.identity n) e orbit
    ⟨T.raw g ∅,⟨⟨∅,sub⟩,g,∅,empty_subset _,rfl⟩,hg⟩

end QAInterp.Cut
#print axioms QAInterp.Cut.coefficient_eq
#print axioms QAInterp.Cut.identity
#print axioms QAInterp.Cut.stable
#print axioms QAInterp.Cut.contains
#print axioms QAInterp.Cut.inside
#print axioms QAInterp.Cut.depth
