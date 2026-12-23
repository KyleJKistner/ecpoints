import MRField.Release.ScoutBlockAction
import MRField.Release.ScoutBlockImage

/-!
# Marked decomposition groups and local cocycles

The host indexes functions by the image of the decomposition map.
Precomposition with that map preserves the size of every local space.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual.Transport
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField Function Filter Topology Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    {M : Type} [AddCommGroup M] (H : AddSubgroup M) [Module (ZMod p) H]
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)
local notation "id₀" => MonoidHom.id (GK B)

variable (v : Point)

variable (F) in
abbrev region : Set (SAV.GK F) :=
  (decompAt B v.2).map (MulEquiv.toMonoidHom back)

variable (F) in
def restrictAt (t : localGal B v.2) : region F v :=
  ⟨back (resK B v.2 t),⟨_,⟨t,rfl⟩,rfl⟩⟩

variable (F) in
theorem onto_local : Surjective (restrictAt F v) := by
  rintro ⟨g,u,⟨t,rfl⟩,rfl⟩
  exact ⟨t,rfl⟩

abbrev local_space (L : AddSubgroup (region F v → M)) :=
  view p H (restrictAt F v) L

abbrev global_space (P : AddSubgroup (SAV.GK F → M)) :=
  view p H back P

variable (ρ : DiscreteAction (SAV.GK F) M)
    (stable : ∀ g : SAV.GK F, ∀ x ∈ H, ρ.act g x ∈ H)

theorem gives_primal (P : AddSubgroup (SAV.GK F → M))
    (cross : P ≤ ρ.cycles) {x : GK B → H} (hx : x ∈ global_space p H P) :
    primal (action p H ρ stable) id₀ x := by
  obtain ⟨z,hz,eq⟩ := hx
  refine ⟨?_,fun g t => Subtype.ext ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      ((cross hz).1.comp_continuous (Arch.continuous_back F)) g] with t ht
    exact Subtype.ext ((eq t).trans (ht.trans (eq g).symm))
  · change (x (g*t)).val = (x g).val + ρ.act (back g) (x t).val
    rw [eq,eq,eq,map_mul,(cross hz).2]

theorem includes_constants (L : AddSubgroup (region F v → M))
    (all : ∀ m ∈ H, (fun g : region F v => ρ.boundary m g.val) ∈ L)
    (t : H) : cob (action p H ρ stable) v t ∈ local_space p H v L :=
  ⟨_,all t.val t.property,fun _ => rfl⟩

theorem global_to_local (P : AddSubgroup (SAV.GK F → M))
    (L : AddSubgroup (region F v → M))
    (imposed : ∀ z ∈ P, (fun g : region F v => z g.val) ∈ L)
    {x : GK B → H} (hx : x ∈ global_space p H P) :
    localize v x ∈ local_space p H v L := by
  obtain ⟨z,hz,eq⟩ := hx
  exact ⟨_,imposed z hz,fun t => eq (resK B v.2 t)⟩

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.region
#print axioms MRScout.Residual.Transport.restrictAt
#print axioms MRScout.Residual.Transport.onto_local
#print axioms MRScout.Residual.Transport.local_space
#print axioms MRScout.Residual.Transport.global_space
#print axioms MRScout.Residual.Transport.gives_primal
#print axioms MRScout.Residual.Transport.includes_constants
#print axioms MRScout.Residual.Transport.global_to_local
