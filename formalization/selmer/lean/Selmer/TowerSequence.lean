import Selmer.TowerScalars
/-!
# The geometric torsion sequence at every integral level

The kernel formula and completeness of the geometric division tower
identify the finite representation with the actual torsion subgroup.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Tower
open Primitive KummerControl
variable {G A R T : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G}
  {W : Tower π L N M} (c : W.Compatible)

def primaryAction : G →* Module.End R (primaryGroup c) where
  toFun g := {
    toFun := fun a => ⟨M g a.val,by
      obtain ⟨n,x,rfl⟩ := represent c a
      exact ⟨n,L g x,W.act n g x⟩⟩
    map_add' := fun a b => Subtype.ext (map_add (M g) a.val b.val)
    map_smul' := by
      intro r a
      obtain ⟨n,x,rfl⟩ := represent c a
      have he : (⟨M g (pointAt c n x).val,show M g (W.t n x) ∈ primaryGroup c from
        ⟨n,L g x,W.act n g x⟩⟩ : primaryGroup c) = pointAt c n (L g x) :=
        Subtype.ext (W.act n g x).symm
      dsimp only [RingHom.id_apply]
      rw [he,scalar_at,scalar_at,← map_smul]
      exact Subtype.ext (W.act n g (r • x)).symm }
  map_one' := by
    apply LinearMap.ext
    intro a
    exact Subtype.ext (show M 1 a.val = a.val by rw [map_one]; rfl)
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro a
    exact Subtype.ext (show M (g*h) a.val = M g (M h a.val) by rw [map_mul]; rfl)

def primaryEmbedding : Embedding (primaryAction c) M where
  i := (primaryGroup c).subtype
  injective := Subtype.val_injective
  act _ _ := rfl

theorem primary_orbits : GlobalTorsion.Orbits (primaryAction c) N := by
  intro y g
  exact (W.orbit y.val g).mono (fun _ h => Subtype.ext h)

theorem primary_divide (n : ℕ) (y : primaryGroup c) :
    ∃ z : primaryGroup c, π ^ n • z = y := by
  obtain ⟨m,x,rfl⟩ := represent c y
  refine ⟨pointAt c (m+n) x,?_⟩
  rw [scalar_at]
  exact Subtype.ext (raise_index c m n x)

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {m : ℕ}
  {L' : G →* Module.End S V} (Q : Level π m L L')

theorem descend_eq {x y} (h : Q.p x = Q.p y) : pointAt c m x = pointAt c m y := by
  apply Subtype.ext
  change W.t m x = W.t m y
  rw [← sub_eq_zero,← map_sub,W.kernel,← Q.kernel,map_sub,h,sub_self]

def torsionMap : V →+ primaryGroup c where
  toFun v := pointAt c m (Q.onto v).choose
  map_zero' := by
    rw [← map_zero (pointAt c m)]
    apply descend_eq c Q
    rw [(Q.onto _).choose_spec,map_zero]
  map_add' v w := by
    rw [← map_add]
    apply descend_eq c Q
    rw [(Q.onto _).choose_spec,map_add,(Q.onto _).choose_spec,(Q.onto _).choose_spec]

theorem torsionMap_eq (x : T) : torsionMap c Q (Q.p x) = pointAt c m x :=
  descend_eq c Q (Q.onto (Q.p x)).choose_spec

def torsionSequence : GlobalTorsion.Sequence Q.ρ (π ^ m) L' (primaryAction c) where
  i := torsionMap c Q
  injective := by
    intro v w h
    obtain ⟨x,rfl⟩ := Q.onto v
    obtain ⟨y,rfl⟩ := Q.onto w
    rw [torsionMap_eq,torsionMap_eq] at h
    rw [← sub_eq_zero,← map_sub,Q.kernel,← W.kernel,map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val h)
  equivariant g v := by
    obtain ⟨x,rfl⟩ := Q.onto v
    rw [← Q.act,torsionMap_eq,torsionMap_eq]
    exact Subtype.ext (W.act m g x)
  scalar r v := by
    obtain ⟨x,rfl⟩ := Q.onto v
    rw [← Q.smul,torsionMap_eq,torsionMap_eq,scalar_at]
  exactness y := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := W.onto_torsion m y.val
        ((scalar_pow c y m).symm.trans (congrArg Subtype.val h))
      exact ⟨Q.p x,(torsionMap_eq c Q x).trans (Subtype.ext hx)⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := Q.onto v
      rw [torsionMap_eq]
      apply Subtype.ext
      rw [scalar_pow]
      exact W.killed m x
  divide := primary_divide c m

end Selmer.KummerPreimage.Tower

#print axioms Selmer.KummerPreimage.Tower.torsionSequence
#print axioms Selmer.KummerPreimage.Tower.primary_orbits
