import MRField.Rotation
import MRField.Exceptional

/-!
# Finite orbits of geometric points

The relevant rank jump is detected by differences inside the last
layer. This formulation keeps the original marking throughout.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Orbit
open Module
variable {k C : Type} [Field k] [NumberField k] (A : AbVar k)
  {χ : Character k} {d : ℕ}

theorem overField (x : Geom A) (χ : Character k) :
    x ∈ ptsAt A χ.cut ↔ ∀ g ∈ χ.ker, A.act g x = x := by
  constructor
  · intro h g hg
    exact fixed A h g (by rwa [χ.fixing])
  intro h
  exact (fieldOf_le A x _).mp
    (IntermediateField.fixedField_antitone (show χ.ker ≤ fixPoint A x from fun g hg => h g hg))

theorem growth (χ : Character k) : Growth A χ.cut ↔
    ∃ x ∈ ptsAt A χ.cut, ∀ n : ℕ, 0 < n → n • x ∉ basePoints A := by
  let f := fun _ : Unit => χ.cut
  exact (@rank_event k _ _ A Unit f (fun _ => χ.galois.1) (fun _ => χ.galois.2)
    (finrank k χ.cut) (fun _ => le_rfl) ()).symm

theorem one : ¬ Growth A (1 : Character k).cut := by
  rw [growth]
  rintro ⟨x,hx,h⟩
  exact h 1 one_pos (by
    rw [one_smul]
    exact A.descent x (fun g => (overField A x _).mp hx g rfl))

def Equivariant [CommGroup C] (φ : GK k →* C) (F : C → Geom A) : Prop :=
  ∀ g i, A.act g (F i) = F (φ g * i)

theorem represent (h : orderOf χ = d) (x : Geom A) (hx : x ∈ ptsAt A χ.cut) :
    ∃ F : Circle d → Geom A, Equivariant A (Character.rotation h) F ∧ F 1 = x := by
  let φ := Character.rotation h
  obtain ⟨s,hs⟩ := (Character.onto h).hasRightInverse
  let F := fun i => A.act (s i) x
  have hf (g : GK k) : F (φ g) = A.act g x := by
    have he : g⁻¹ * s (φ g) ∈ χ.ker := by
      rw [← Character.rotation_ker h,MonoidHom.mem_ker,map_mul,map_inv,hs,inv_mul_cancel]
    have hfix := (overField A x χ).mp hx _ he
    change A.act _ x = _
    rw [← mul_inv_cancel_left g (s (φ g)), A.act_mul,hfix]
  refine ⟨F,?_,by simpa only [map_one,A.act_one] using hf 1⟩
  intro g i
  obtain ⟨t,rfl⟩ := Character.onto h i
  change A.act g (F (φ t)) = F (φ g * φ t)
  rw [hf,← map_mul,hf,A.act_mul]

theorem point (h : orderOf χ = d) (F : Circle d → Geom A)
    (he : Equivariant A (Character.rotation h) F) : F 1 ∈ ptsAt A χ.cut := by
  apply (overField A _ _).mpr
  intro g hg
  rw [he, (MonoidHom.mem_ker.mp (show g ∈ (Character.rotation h).ker by
    rwa [Character.rotation_ker])),one_mul]

end Orbit
end MRField
#print axioms MRField.Orbit.represent
