import MRField.RootSet
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Roots of unity, trivial readings, and unramifiedness of the auxiliary field
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

theorem contains_root (h : K ≤ L) (hf : GKrel K L ≤ fixes n F)
    (t : Kˣ) (ht : t ∈ F) (x : qbar) (hx : x^n = inclQbar K t) : (x : ℂ) ∈ L := by
  apply (forall_GK_apply_eq_iff L).mp
  intro g hg
  let g' : GK K := ⟨g,GK_antitone h hg⟩
  exact hf (show g' ∈ GKrel K L from hg) x (root_iff.mpr ⟨t,ht,hx⟩)

theorem contains_primitive (h : K ≤ L) (hf : GKrel K L ≤ fixes n F) (h₁ : 1 ∈ F) :
    ∃ ζ : L, IsPrimitiveRoot ζ n := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar n
  have hm := contains_root h hf 1 h₁ x (by rw [Units.val_one,map_one,hx.pow_eq_one])
  let ζ : L := ⟨x,hm⟩
  exact ⟨ζ,IsPrimitiveRoot.of_map_of_injective (f := inclQbar L)
    (show IsPrimitiveRoot (inclQbar L ζ) n from hx) (inclQbar L).injective⟩

theorem complex (hζ : IsPrimitiveRoot ζ n) (hn : 2 < n) : IsTotallyComplex L :=
  nrRealPlaces_eq_zero_iff.mp (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn hζ)

theorem silent (h : K ≤ L) (hf : GKrel K L ≤ fixes n F)
    (hζ : IsPrimitiveRoot ζ n) (g : GK L) (t : Kˣ) (ht : t ∈ F) :
    Symbols.evaluate hζ (inc h) g t = 1 := by
  let x := Kummer.root n t
  have hm := contains_root h hf t ht x (Kummer.root_pow t)
  have he : g.val x = x := (forall_GK_apply_eq_iff L).mpr hm g.val g.prop
  change Kummer.symbol hζ (Units.map (inc h).toMonoidHom t) g = 1
  rw [Kummer.symbol_apply_of_pow hζ _ g (x := x) (Kummer.root_pow t),he]
  exact div_self (Kummer.root_ne t)

theorem clear (h : K ≤ M) (hf : GKrel K L = GKrel K M ⊓ fixes n F)
    (hm : Clear M r) (hr : ¬ r.val ∣ n)
    (hu : ∀ v : FinPlace K, v.resPrime = r → ∀ t ∈ F, isUnitAt v t) : Clear L r := by
  intro ι g hg
  let g' : GK K := ⟨resQ ι g,(hm.below h) ι hg⟩
  change g' ∈ GKrel K L
  rw [hf]
  refine ⟨hm ι hg,?_⟩
  intro x hx
  obtain ⟨t,ht,he⟩ := root_iff.mp hx
  have hv : (finPlace K ι).resPrime = r := Subtype.ext (resPrime_finPlace K ι)
  have ho : (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t) = 0 :=
    Idele.mem_subgroup_ord.mpr (hu _ hv _ ht)
  exact Kummer.inertia_fix ι hr t (ho.symm ▸ dvd_zero _) he ⟨hg,(hm.below h) ι hg⟩

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.contains_primitive
#print axioms MRField.Auxiliary.clear
