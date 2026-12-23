import MRField.Prescribe
import MRField.Poles
import MRField.PrimitiveRead

/-!
# Independent power-residue readings at old uniformizers

The valuations at the selected places are the coordinate functionals.
The theorem works over every auxiliary field unramified there.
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

theorem above_unramified (i : K →+* L) (v : FinPlace K)
    (h : Frobenius.Clear L v.resPrime) :
    ∃ w : FinPlace L, w.comap i = v ∧ w.relE i = 1 := by
  obtain ⟨w,rfl⟩ := FinPlace.comap_surjective i v
  have he : (w.comap i).resPrime = w.resPrime :=
    FinPlace.resPrime_comap _ _
  rw [he] at h
  obtain ⟨ρ,hρ⟩ := exists_finPlace L w
  have hc : w.e = 1 := hρ ▸ (inertia_le_localGal_iff ..).mp (h ρ)
  exact ⟨w,rfl,Nat.eq_one_of_dvd_one
    (dvd_of_mul_left_eq _ ((FinPlace.e_eq (w := w) (i := i) rfl).symm.trans hc))⟩

theorem upstairs_ord (hw : w.comap i = v) (he : w.relE i = 1) (x : Kˣ) :
    w.ord (w.place.algebraUnits (Units.map i.toMonoidHom x)) =
      v.ord (v.place.algebraUnits x) := by
  have h : (fin w).comap i = fin v := FinPlace.over hw
  rw [← Place.mapUnits_algebraUnits h,FinPlace.ord_mapUnits h,he,Nat.cast_one,one_mul]

theorem independent (hζ : IsPrimitiveRoot ζ n) (i : K →+* L)
    (ht : Function.Injective t) (hs : ∀ j, t j ∉ S) (ha : ∀ j, Pole S (t j) (α j))
    (hu : ∀ j, Frobenius.Clear L (t j).resPrime) (y : I → rootsOfUnity n qbar) :
    ∃ g : GK L, ∀ j, evaluate hζ i g (α j) = ((y j).val : qbar) := by
  choose w hw hw' using fun j => above_unramified i (t j) (hu j)
  obtain ⟨g,hg⟩ := readings hζ w y
  refine ⟨g,fun j => ?_⟩
  change Kummer.symbol hζ (Units.map i.toMonoidHom (α j)) g = _
  rw [hg]
  apply congrArg Units.val
  change (∏ l, (y l).val ^
    (w l).ord ((w l).place.algebraUnits (Units.map i.toMonoidHom (α j)))) = _
  rw [Finset.prod_eq_single j]
  · have h : (t j).ord ((t j).place.algebraUnits (α j)) = 1 := (ha j).normalized
    rw [upstairs_ord (hw j) (hw' j),h,zpow_one]
  · intro l _ hne
    have h : (t l).ord ((t l).place.algebraUnits (α j)) = 0 :=
      Idele.mem_subgroup_ord.mpr ((ha j).away (t l) (hs l) (fun e => hne (ht e)))
    rw [upstairs_ord (hw l) (hw' l),h,zpow_zero]
  · simp

end Symbols
end MRField
#print axioms MRField.Symbols.independent
