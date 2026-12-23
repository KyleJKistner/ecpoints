import MRField.RealRows

/-! # The exceptional kernel is the space on a proper subgroup -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows Module
open scoped Classical
variable {G M D : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [Group D]
    {p : ℕ} [hp : Fact p.Prime] {φ : G →* D}
    {ρ : DiscreteAction G M} {H : AddSubgroup M} {E : AddSubgroup (G → M)}

namespace Actual
variable [Finite E] (a : Actual p φ ρ H E)
    (U : Submodule (ZMod p) a.rows.H)

def group : AddSubgroup M := U.toAddSubgroup.map H.subtype

theorem below : a.group U ≤ H := by
  rintro _ ⟨x,_,rfl⟩
  exact x.prop

theorem group_mem (x : H) : x.val ∈ a.group U ↔ x ∈ U := by
  constructor
  · rintro ⟨t,ht,he⟩
    have h : (t : H) = x := Subtype.ext he
    exact h ▸ (show (t : H) ∈ U from ht)
  exact fun h => ⟨x,h,rfl⟩

theorem proper (hn : U ≠ ⊤) : a.group U < H := by
  apply lt_of_le_of_ne (a.below U)
  intro he
  exact hn (top_unique fun x _ => (a.group_mem U x).mp (he.symm ▸ x.prop))

theorem invariant (hu : ScalarRows.stable a.rows U) (g : G) : a.group U ≤ (a.group U).comap (ρ.act g) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hu g x hx,rfl⟩

theorem kernel (z : E) : z ∈ (project a.rows U).ker ↔ ∀ g, z.val g ∈ a.group U := by
  exact (kernel_iff a.rows U z).trans
    (forall_congr' fun g => (a.group_mem U (a.eval g z)).symm)

theorem comparison (T : AddSubgroup (G → M))
    (he : ∀ z, z ∈ T ↔ z ∈ E ∧ ∀ g, z g ∈ a.group U) :
    finrank (ZMod p) (project a.rows U).ker = Nat.log p (Nat.card T) := by
  let W := (project a.rows U).ker
  have : Finite a.rows.E := inferInstanceAs (Finite E)
  have : Finite W := inferInstanceAs (Finite (project a.rows U).ker)
  let f : W → T := fun z => ⟨z.val.val,(he _).mpr ⟨z.val.prop,(a.kernel U z.val).mp z.prop⟩⟩
  have hi : Function.Bijective f := by
    constructor
    · intro x y h
      have he : x.val.val = y.val.val := congrArg (fun z : T => z.val) h
      apply Subtype.ext
      exact (show (x.val : E) = y.val from Subtype.ext he)
    intro t
    obtain ⟨hz,hv⟩ := (he _).mp t.prop
    exact ⟨⟨⟨t.val,hz⟩,(a.kernel U _).mpr hv⟩,rfl⟩
  exact (finrank_log (p := p) W).trans (congrArg (Nat.log p)
    (Nat.card_congr (Equiv.ofBijective f hi)))

end Actual
end MRField.Detection
#print axioms MRField.Detection.Actual.comparison
