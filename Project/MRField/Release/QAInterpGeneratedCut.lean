import MRField.Release.QAInterpCutStable

/-! Realizations in the original constituent, the generated lattice,
or any larger stable lattice containing the same proper coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7400
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open Finset SAV
open scoped Classical

def subAction {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : G →* Module.End R V) (L : Submodule R V)
    (stable : ∀ g, ∀ z ∈ L, ρ g z ∈ L) : G →* Module.End R L where
  toFun g := (ρ g).restrict (stable g)
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ρ 1 z.val = z.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ρ (g*h) z.val = ρ g (ρ h z.val)
    rw [map_mul]
    rfl

namespace Cut
variable {k : Type} [Field k] [NumberField k] {p m t l M n : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V} {j : Fin l} {J : Finset (Fin l)}
    (T : Cut F u v b ρ x c j J)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "X" => shifted F u v (actSign p t b) ρ x c

theorem original :
    ∃ Z : QACorner.Facets π j J (GK k) V, T.Realizes LinearMap.id ρ 0 Z := by
  apply T.to_lattice LinearMap.id ρ (fun _ _ h => h) (fun _ _ => rfl)
  apply (Scaled.fits_iff π 0 _ _ X D T.reg T.raw T.read).mpr
  intro g H _
  exact ⟨T.raw g H,by rw [pow_zero,one_smul]⟩

theorem on_lattice (L : Submodule (Coeff.O p t) V)
    (stable : ∀ g, ∀ z ∈ L, ρ g z ∈ L)
    (mem : ∀ g, ∀ H ⊂ D, T.raw g H ∈ L) :
    ∃ Z : QACorner.Facets π j J (GK k) L,
      T.Realizes L.subtype (subAction ρ L stable) 0 Z := by
  apply T.to_lattice L.subtype (subAction ρ L stable) Subtype.val_injective (fun _ _ => rfl)
  apply (Scaled.fits_iff π 0 _ _ X D T.reg T.raw T.read).mpr
  intro g H hh
  exact ⟨⟨T.raw g H,mem g H hh⟩,by rw [pow_zero,one_smul]; rfl⟩

theorem generated (n : ℕ) :
    ∃ Z : QACorner.Facets π j J (GK k) (T.lattice n),
      T.Realizes (T.lattice n).subtype (subAction ρ (T.lattice n) (T.stable n)) 0 Z :=
  T.on_lattice (T.lattice n) (T.stable n) (T.contains n)

theorem in_family {ι : Type} (L : ι → Submodule (Coeff.O p t) V)
    (stable : ∀ i g, ∀ z ∈ L i, ρ g z ∈ L i) (i : ι) (le : T.lattice n ≤ L i) :
    ∃ (ρ' : GK k →* Module.End (Coeff.O p t) ↥(⨆ i, L i))
      (Z : QACorner.Facets π j J (GK k) ↥(⨆ i, L i)),
      (∀ g z, (ρ' g z).val = ρ g z.val) ∧ T.Realizes (⨆ i, L i).subtype ρ' 0 Z := by
  let U := ⨆ i, L i
  have holds (g : GK k) : U ≤ U.comap (ρ g) := by
    refine iSup_le fun a x hx => ?_
    exact (le_iSup L a : L a ≤ U) (stable a g x hx)
  obtain ⟨Z,hZ⟩ := T.on_lattice U (fun g _ h => holds g h) (fun g H h =>
    (le_iSup L i : L i ≤ U) (le (T.contains n g H h)))
  exact ⟨_,Z,fun _ _ => rfl,hZ⟩

end Cut
end QAInterp
#print axioms QAInterp.subAction
#print axioms QAInterp.Cut.original
#print axioms QAInterp.Cut.on_lattice
#print axioms QAInterp.Cut.generated
#print axioms QAInterp.Cut.in_family
