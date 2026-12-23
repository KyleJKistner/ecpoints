import MRField.Independent
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The actual finite quotient for a list of outgoing readings
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Symbols
open Local Prime.PIT Place
open CFT.Kummer
variable {L : IntermediateField ℚ ℂ} [NumberField L] {p n : ℕ}
  [Fact p.Prime] [NeZero n] {ζ : L} {ι : qbar →+* Qpbar p} {σ : GK L}

open Ray
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {w : FinPlace L} {i : K →+* L}

variable {I : Type} [Fintype I] {S : Finset (FinPlace K)}
  {t : I → FinPlace K} {α : I → Kˣ}

abbrev GroupOf (I : Type) (n : ℕ) := I → rootsOfUnity n qbar

def groupMap (hζ : IsPrimitiveRoot ζ n) (i : K →+* L) (α : I → Kˣ) :
    GK L →* GroupOf I n :=
  MonoidHom.pi fun j =>
    let a := Units.map i.toMonoidHom (α j)
    (Kummer.symbol hζ a).toUnits.codRestrict _ fun g => by
      apply Units.ext
      change Kummer.symbol hζ a g ^ n = 1
      rw [← Char.pow_apply,symbol_pow]
      rfl

theorem groupMap_eval (hζ : IsPrimitiveRoot ζ n) (i : K →+* L) (α : I → Kˣ)
    (g : GK L) (j : I) :
    ((groupMap hζ i α g j).val : qbar) = evaluate hζ i g (α j) := rfl

theorem groupMap_lc (hζ : IsPrimitiveRoot ζ n) (i : K →+* L) (α : I → Kˣ) :
    IsLocallyConstant (groupMap hζ i α) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h (j : I) := (IsLocallyConstant.iff_eventually_eq _).mp
    (Kummer.symbol hζ (Units.map i.toMonoidHom (α j))).locallyConstant g
  filter_upwards [eventually_all.mpr h] with x hx
  exact funext fun j => Subtype.ext (Units.ext (hx j))

theorem groupMap_onto (hζ : IsPrimitiveRoot ζ n) (i : K →+* L)
    (ht : Function.Injective t) (hs : ∀ j, t j ∉ S) (ha : ∀ j, Pole S (t j) (α j))
    (hu : ∀ j, Frobenius.Clear L (t j).resPrime) :
    Function.Surjective (groupMap hζ i α) := by
  intro y
  obtain ⟨g,hg⟩ := independent hζ i ht hs ha hu y
  exact ⟨g,funext fun j => Subtype.ext (Units.ext (hg j))⟩

theorem exponent (x : GroupOf I n) : x ^ n = 1 := by
  funext j
  rw [Pi.pow_apply,Pi.one_apply]
  exact Subtype.ext (show (x j).val ^ n = 1 from (x j).prop)

theorem size : Nat.card (GroupOf I n) = n ^ (Fintype.card I) := by
  rw [GroupOf,Nat.card_fun,HasEnoughRootsOfUnity.natCard_rootsOfUnity,Nat.card_eq_fintype_card]

theorem trivial_inertia (hζ : IsPrimitiveRoot ζ n) (i : K →+* L)
    (ha : ∀ j, isUnitAt (finPlace L ι) (Units.map i.toMonoidHom (α j)))
    (hn : ¬ p ∣ n) {g : localGal L ι} (hg : g.val ∈ inertia p) :
    groupMap hζ i α (resK L ι g) = 1 := by
  refine funext (fun j => Subtype.ext (Units.ext ?_))
  refine symbol_inertia ι hζ hn (Units.map i.toMonoidHom (α j)) ?_ g hg
  have h₀ : (finPlace L ι).ord
      ((fin (finPlace L ι)).algebraUnits (Units.map i.toMonoidHom (α j))) = 0 :=
    Idele.mem_subgroup_ord.mpr (ha j)
  rw [h₀]
  exact dvd_zero _

end Symbols
end MRField
#print axioms MRField.Symbols.groupMap_onto
