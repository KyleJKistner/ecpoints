import MRField.Release.ScoutInertia
import OAI.NumberTheory.Transcendence.Arith.Place.Log

/-!
# A finite list of tests for the entire local character

Finite index of local p-th powers works at the residue characteristic
as well. There is no dependence on a moving support or on the size of
the global character space.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
  (fix : ∀ g, tateLine K p g = 1)
local notation "U₀" => (Place.Completion (Place.fin (finPlace K ι)))ˣ
local notation "N₀" => MonoidHom.range (powMonoidHom (α := U₀) p)

variable (K p) in
def localClass (a : Kˣ) : U₀ ⧸ N₀ :=
  QuotientGroup.mk' N₀ ((finPlace K ι).place.algebraUnits a)

include fix in
theorem equal_local {a b : Kˣ} (e : localClass K p ι a = localClass K p ι b)
    (g : localGal K ι) :
    Kummer.cocycle p a (resK K ι g) = Kummer.cocycle p b (resK K ι g) := by
  obtain ⟨ζ,hζ⟩ := Detection.primitive fix
  have he : (finPlace K ι).place.algebraUnits (a/b) ∈ N₀ := by
    rw [map_div]
    exact QuotientGroup.eq_iff_div_mem.mp e
  obtain ⟨y,hy⟩ := he
  have E := CFT.Kummer.symbol_local ι hζ (a/b) g ⟨y,hy⟩
  rw [map_div, CFT.Char.div_apply, div_eq_one_iff_eq ((CFT.Kummer.symbol hζ b).ne_zero _)] at E
  apply injective_tateChar p
  rw [Kummer.char_eq,Kummer.char_eq]
  exact E

include fix in
theorem tests :
    ∃ T : Finset (localGal K ι), ∀ a : Kˣ,
      (∀ g ∈ T, Kummer.cocycle p a (resK K ι g) = 0) →
        ∀ g : localGal K ι, Kummer.cocycle p a (resK K ι g) = 0 := by
  have : Subgroup.FiniteIndex N₀ := (finPlace K ι).finiteIndex_pow_range (NeZero.ne p)
  let J : Set (U₀ ⧸ N₀) := {x | ∃ a : Kˣ, localClass K p ι a = x ∧
    ∃ g : localGal K ι, Kummer.cocycle p a (resK K ι g) ≠ 0}
  have : Finite J := inferInstance
  let _ := Fintype.ofFinite J
  have sel (j : J) : ∃ (a : Kˣ) (g : localGal K ι),
      localClass K p ι a = j.val ∧ Kummer.cocycle p a (resK K ι g) ≠ 0 := by
    obtain ⟨a,ha,g,hg⟩ := j.property
    exact ⟨a,g,ha,hg⟩
  choose a g h using sel
  refine ⟨Finset.univ.image g,fun b hb u => ?_⟩
  by_contra hu
  let j : J := ⟨_,b,rfl,u,hu⟩
  exact (h j).2 ((equal_local ι fix (b := b) (h j).1 (g j)).trans
    (hb _ (Finset.mem_image_of_mem g (Finset.mem_univ j))))

end MRScout.Residual
#print axioms MRScout.Residual.localClass
#print axioms MRScout.Residual.equal_local
#print axioms MRScout.Residual.tests
