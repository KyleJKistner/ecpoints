import MRField.Letter

/-!
# Extending a single label through a finite idèle quotient

This permits a fixed choice for each varying local label. The construction
works also with an additional open subgroup in the kernel.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

theorem extend_quotient {G B : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group B] [TopologicalSpace B] {U : Subgroup G} [U.FiniteIndex]
    (hop : IsOpen (U : Set G)) (u : B →* G) (a : CFT.Char B) (h : U.comap u ≤ a.ker) :
    ∃ χ : Char.ann U, ∀ x, χ.val (u x) = a x := by
  let f := QuotientGroup.mk' U
  have hk : (f.comp u).ker ≤ a.ker := by
    intro x hx
    apply h
    exact (QuotientGroup.eq_one_iff (N := U) (u x)).mp hx
  obtain ⟨g,hg⟩ := extends_char (f.comp u) a.toMonoidHom hk
  exact ⟨Char.dualIncl hop g.toHomUnits,fun x => hg x⟩

theorem extend {U : Subgroup (Idele K)} (hop : IsOpen (U : Set (Idele K)))
    (hd : diag.range ≤ U) (a : CFT.Char v.place.subgroup) (ha : U.comap (unit v.place) ≤ a.ker) :
    ∃ ψ : Hecke K, ψ ∈ Hecke.ann U ∧ reading v ψ = a := by
  have := Idele.finiteIndex hop hd
  obtain ⟨χ,hχ⟩ := extend_quotient hop (unit v.place) a ha
  let ψ := (Hecke.annEquiv hd).symm χ
  exact ⟨ψ.val,ψ.property,CFT.Char.ext hχ⟩

theorem extend_at (hg : Good S n) (hn : n ≠ 0) (hv : v ∉ S) (a : Alphabet n v) :
    ∃ ψ ∈ allowed (insert v S) n, reading v ψ = a.val := by
  rw [allowed_eq]
  refine extend (open_ray hn (finite_region _)) le_sup_right _ ?_
  rw [region_insert,strip (finite_region S) hg (mt in_region.mp hv)]
  exact a.property

/-- A section of the local restriction at each place outside S. -/
structure Section (S : Finset (FinPlace K)) (n : ℕ) where
  lift : ∀ (v : FinPlace K), Letter n v → Hecke K
  ok : ∀ (v : FinPlace K), v ∉ S → ∀ a : Letter n v,
    lift v a ∈ allowed (insert v S) n ∧ reading v (lift v a) = a.val.val

theorem section_exists (hg : Good S n) (hn : n ≠ 0) : Nonempty (Section S n) := by
  have h : ∀ v : FinPlace K, ∀ a : Letter n v, ∃ ψ : Hecke K,
      v ∉ S → ψ ∈ allowed (insert v S) n ∧ reading v ψ = a.val.val := by
    intro v a
    by_cases hv : v ∈ S
    · exact ⟨1,fun he => (he hv).elim⟩
    obtain ⟨ψ,hψ⟩ := extend_at hg hn hv a.val
    exact ⟨ψ,fun _ => hψ⟩
  choose f hf using h
  exact ⟨⟨f,fun v hv a => hf v a hv⟩⟩

end Ray
end MRField
#print axioms MRField.Ray.section_exists
