import MRField.Release.Selmer.ContinuousTailExtension

/-!
# Joining degrees two and three to the full continuous fibre

Nested products and ordinary curried cochains agree in degrees two
and three. Here the degree-three identification is a linear
equivalence, and its transported differential has the prescribed
kernel and composes to zero with the next map.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive Boundary ContinuousFibre ProjectiveTables Bar

variable {E V G H S : Type*}

def pack2 (z : G → G → V) (t : Args G 2) := z t.1 t.2.1
def pack3 (z : G → G → G → V) (t : Args G 3) := z t.1 t.2.1 t.2.2.1

def unpack2 (z : Args G 2 → V) (g h : G) := z (g,h,PUnit.unit)
def unpack3 (z : Args G 3 → V) (g h k : G) := z (g,h,k,PUnit.unit)

theorem pack2_lc {N : G → Filter G} {z : G → G → V} (hz : LC₂ N z) :
    LC₁ (argFilter N 2) (pack2 z) := by
  intro t
  have ht : Tendsto (fun x : Args G 2 => (x.1,x.2.1)) (argFilter N 2 t)
      (pairFilter N (t.1,t.2.1)) := both first (first.comp last)
  exact ht.eventually ((pair_iff N z).mpr hz _)

theorem pack3_lc {N : G → Filter G} {z : G → G → G → V} (hz : LC₃ N z) :
    LC₁ (argFilter N 3) (pack3 z) := by
  intro t
  have ht : Tendsto (fun x : Args G 3 => (x.1,x.2.1,x.2.2.1)) (argFilter N 3 t)
      (tripleFilter N (t.1,t.2.1,t.2.2.1)) :=
    both first (both (first.comp last) (first.comp (last.comp last)))
  exact ht.eventually ((triple_iff N z).mpr hz _)

theorem unpack2_lc {N : G → Filter G} {z : Args G 2 → V}
    (hz : LC₁ (argFilter N 2) z) : LC₂ N (unpack2 z) := by
  apply (pair_iff N _).mp
  intro t
  have ht : Tendsto (fun x : G × G => ((x.1,x.2,PUnit.unit) : Args G 2))
      (pairFilter N t) (argFilter N 2 (t.1,t.2,PUnit.unit)) :=
    both first (both last (tendsto_pure.mpr (Eventually.of_forall fun _ => rfl)))
  exact ht.eventually (hz _)

theorem unpack3_lc {N : G → Filter G} {z : Args G 3 → V}
    (hz : LC₁ (argFilter N 3) z) : LC₃ N (unpack3 z) := by
  apply (triple_iff N _).mp
  intro t
  have ht : Tendsto (fun x : G × G × G => ((x.1,x.2.1,x.2.2,PUnit.unit) : Args G 3))
      (tripleFilter N t) (argFilter N 3 (t.1,t.2.1,t.2.2,PUnit.unit)) :=
    both first (both (first.comp last)
      (both (last.comp last) (tendsto_pure.mpr (Eventually.of_forall fun _ => rfl))))
  exact ht.eventually (hz _)

variable [CommRing E] [AddCommGroup V] [Module E V] [Group G] {A : Sites G S} {L : G →* Module.End E V} {N : G → Filter G}
    {O : ∀ v, A.D v → Filter (A.D v)} {F : Diagram A L N O}

theorem pack_d2 (L : G →* Module.End E V) (z : G → G → V) :
    pack3 (d2 L z) = bar L 2 (pack2 z) := by
  funext t
  simp only [pack3,d2,bar,internal,pack2]
  abel

theorem bar_d2 (L : G →* Module.End E V) (z : G → G → V) :
    bar L 3 (pack3 (d2 L z)) = 0 := by
  rw [pack_d2]
  exact bar_bar L 2 _

theorem local_bridge [Group H] (L : G →* Module.End E V) (r : H →* G)
    (z : G → G → V) (u : H → H → V) (a : H → V) (t : Args H 3) :
    pack3 (d2 L z) (reindex r 3 t) - pack3 (d2 (L.comp r) u) t -
      bar (L.comp r) 2 (pack2 ((fun g h => z (r g) (r h)) - u - d1 (L.comp r) a)) t = 0 := by
  simp only [pack3,d2,bar,internal,pack2,d1,Pi.sub_apply,reindex,MonoidHom.comp_apply,
    map_mul,Module.End.mul_apply,map_sub,map_add,mul_assoc]
  abel

namespace Extension
variable (T : Extension F)

def pack (z : F.Z) : T.C 0 :=
  (⟨pack3 z.val.1,pack3_lc ((F.mem_Z _).mp z.property).1⟩,
    fun v => ⟨pack3 (z.val.2.1 v),by
      have hz := ((F.mem_Z _).mp z.property).2.1 v
      rw [T.degree3 v] at hz
      exact ⟨pack3_lc hz.1,fun t => hz.2 t.1 t.2.1 t.2.2.1⟩⟩,
    fun v => ⟨pack2 (z.val.2.2 v),pack2_lc (((F.mem_Z _).mp z.property).2.2 v)⟩)

def unpack (x : T.C 0) : F.Z :=
  ⟨(unpack3 x.1.val,fun v => unpack3 (x.2.1 v).val,fun v => unpack2 (x.2.2 v).val),by
    refine (F.mem_Z _).mpr ⟨unpack3_lc x.1.property,?_,fun v => unpack2_lc (x.2.2 v).property⟩
    intro v
    rw [T.degree3 v]
    exact ⟨unpack3_lc (x.2.1 v).property.1,
      fun g h k => (x.2.1 v).property.2 (g,h,k,PUnit.unit)⟩⟩

def bridge : F.Z ≃ₗ[E] T.C 0 where
  toFun := T.pack
  invFun := T.unpack
  left_inv _ := rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      apply funext
      rintro ⟨_,_,_,⟨⟩⟩
      rfl
    apply Prod.ext
    · funext v
      apply Subtype.ext
      apply funext
      rintro ⟨_,_,_,⟨⟩⟩
      rfl
    funext v
    apply Subtype.ext
    apply funext
    rintro ⟨_,_,⟨⟩⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def g : F.Y →ₗ[E] T.C 0 := T.bridge.toLinearMap ∘ₗ F.differential₂

theorem criterion (z : F.Y) :
    T.g z = 0 ↔ Subcomplex.upper A L z.val = 0 :=
  (T.bridge.map_eq_zero_iff).trans (F.criterion z)

theorem z₃ : T.d 0 ∘ₗ T.g = 0 := by
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · exact Subtype.ext (bar_d2 L z.val.1)
  apply Prod.ext
  · exact funext fun v => Subtype.ext (bar_d2 (L.comp (A.loc v)) (z.val.2.1 v))
  funext v
  exact Subtype.ext (funext (local_bridge L (A.loc v) z.val.1 (z.val.2.1 v) (z.val.2.2 v)))

end Extension
end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.Extension.bridge
#print axioms Selmer.ContinuousTail.Extension.criterion
#print axioms Selmer.ContinuousTail.Extension.z₃
