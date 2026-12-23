import MRField.ReadGroup
import MRField.RelativeCount

/-!
# Ramification control in the varying field

Take the fixed base and discard rational primes under the exceptional
places and the old support. The varying quotient is unramified everywhere
else, without an assumed bound for the discriminant of the new field.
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

open Frobenius
variable {M : IntermediateField ℚ ℂ} [NumberField M] {r : Nat.Primes}
  {R : Finset Nat.Primes}

structure Safe (S : Finset (FinPlace K)) (t : I → FinPlace K)
    (L : IntermediateField ℚ ℂ) [NumberField L] (n : ℕ) (r : Nat.Primes) : Prop where
  clear : Clear L r
  tame : ¬ r.val ∣ n
  reserve : ∀ v ∈ S, v.resPrime ≠ r
  support : ∀ j, (t j).resPrime ≠ r

theorem Safe.units (h : Safe S t L n r) (ha : ∀ j, Pole S (t j) (α j))
    (v : FinPlace K) (hv : v.resPrime = r) (j : I) : isUnitAt v (α j) :=
  (ha j).away v (fun h' => h.reserve v h' hv)
    (fun e => h.support j (e ▸ hv))

theorem Safe.extension {hζ : IsPrimitiveRoot ζ n} (h : Safe S t L n r)
    (ha : ∀ j, Pole S (t j) (α j)) (hM : Corresponds (groupMap hζ i α) ⊥ M) :
    Clear M r := by
  intro ρ g hg
  let g' : localGal L ρ := ⟨g,h.clear ρ hg⟩
  have hv : (finPlace L ρ).resPrime = r := Subtype.ext (resPrime_finPlace L ρ)
  have hv' : ((finPlace L ρ).comap i).resPrime = r :=
    (FinPlace.resPrime_comap _ _).trans hv
  have hu (j : I) : isUnitAt (finPlace L ρ) (Units.map i.toMonoidHom (α j)) :=
    unit_up (w := finPlace L ρ) (v := (finPlace L ρ).comap i) rfl _
      (h.units ha _ hv' j)
  exact (hM.2 (resK L ρ g')).mpr (Subgroup.mem_bot.mpr
    (trivial_inertia hζ i hu h.tame hg))

def exclude (S : Finset (FinPlace K)) (t : I → FinPlace K) (R : Finset Nat.Primes) :=
  R ∪ S.image FinPlace.resPrime ∪ Finset.univ.image (fun j => (t j).resPrime)

theorem safe_exclude (h : ∀ r ∉ R, Clear L r ∧ ¬ r.val ∣ n)
    (hr : r ∉ exclude S t R) : Safe S t L n r := by
  simp only [exclude,Finset.mem_union,not_or,Finset.mem_image,not_exists,not_and,
    Finset.mem_univ,true_implies] at hr
  exact ⟨(h r hr.1.1).1,(h r hr.1.1).2,hr.1.2,hr.2⟩

end Symbols
end MRField
#print axioms MRField.Symbols.Safe.extension
