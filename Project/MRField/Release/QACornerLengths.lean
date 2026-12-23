import MRField.Drops

/-!
# Transporting the actual forbidden lengths

An injection which identifies every parameter kernel also identifies
the first-digit filtration. This lets a comparison use the host's list
even when the allowed cochains have first been cut to primary torsion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace QACorner
open MRField MRField.LiftGap
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {D : AddMonoid.End M} {E : AddMonoid.End N}
structure KernelMatch (D : AddMonoid.End M) (E : AddMonoid.End N) where
  j : N →+ M
  inj : Function.Injective j
  comm : ∀ x, j (E x) = D (j x)
  full : ∀ n (x : M), (D^n) x = 0 → ∃ y, j y = x

namespace KernelMatch
variable (m : KernelMatch D E)

theorem killed (n : ℕ) (x : N) : (D^n) (m.j x) = 0 ↔ (E^n) x = 0 := by
  rw [← powers m.comm,← map_zero m.j,m.inj.eq_iff]

theorem digit (i : ℕ) (x : N) : m.j x ∈ digits D i ↔ x ∈ digits E i := by
  constructor
  · rintro ⟨y,k,e⟩
    obtain ⟨z,rfl⟩ := m.full _ y ((level.mem _ _).mp k)
    exact ⟨z,(m.killed _ z).mp k,m.inj ((powers m.comm i z).trans e)⟩
  rintro ⟨y,k,rfl⟩
  exact ⟨m.j y,(m.killed _ y).mpr k,(powers m.comm i y).symm⟩

include m in
theorem inclusion (i j : ℕ) : digits D i ≤ digits D j ↔ digits E i ≤ digits E j := by
  refine ⟨fun h x hx => (m.digit j _).mp (h ((m.digit i _).mpr hx)),fun h x hx => ?_⟩
  obtain ⟨y,rfl⟩ := m.full 1 x (by rw [pow_one]; exact in_ker _ _ hx)
  exact (m.digit j _).mpr (h ((m.digit i _).mp hx))

include m in
theorem changes_eq : changes D = changes E := by
  ext i
  change (digits D (i+1) < digits D i) ↔ (digits E (i+1) < digits E i)
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge,m.inclusion,m.inclusion]

include m in
theorem finite [Finite D.ker] : Finite E.ker := by
  let f : E.ker → D.ker := fun x => ⟨m.j x.val,by
    change D (m.j x.val) = 0
    rw [← m.comm,show E x.val = 0 from x.property,map_zero]⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (m.inj (congrArg Subtype.val e)))

include m in
theorem lengths_eq [Finite D.ker] [Finite E.ker] : lengths D = lengths E := by
  have he : (few D).toFinset = (few E).toFinset := by
    ext i
    rw [Set.Finite.mem_toFinset,Set.Finite.mem_toFinset,m.changes_eq]
  exact congrArg (Finset.image (fun i => i+1)) he

end KernelMatch
end QACorner
#print axioms QACorner.KernelMatch.digit
#print axioms QACorner.KernelMatch.finite
#print axioms QACorner.KernelMatch.lengths_eq
