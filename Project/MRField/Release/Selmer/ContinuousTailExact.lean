import MRField.Release.Selmer.ContinuousTail
import MRField.Release.Selmer.ProjectiveTablesFibre

/-!
# Exactness of the residual Selmer tail from the constituent complexes

In degree at least four, vanishing of global, positive and local
cohomology above two suffices. In degree three the extra condition
is surjectivity of restriction minus inclusion on second cohomology.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive Boundary ContinuousFibre ProjectiveTables

variable {E V W : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W]

abbrev multiples (I : Ideal E) (V : Type*) [AddCommGroup V] [Module E V] :=
  I • (⊤ : Submodule E V)

theorem pair_mem (I : Ideal E) (z : V × W) :
    z ∈ multiples I (V × W) ↔ z.1 ∈ multiples I V ∧ z.2 ∈ multiples I W := by
  constructor
  · exact fun h => ⟨map_mem I (LinearMap.fst E V W) h,map_mem I (LinearMap.snd E V W) h⟩
  rintro ⟨a,b⟩
  have e : LinearMap.inl E V W z.1 + LinearMap.inr E V W z.2 = z := by
    apply Prod.ext
    · exact add_zero _
    · exact zero_add _
  rw [← e]
  exact Submodule.add_mem _ (map_mem I (LinearMap.inl E V W) a)
    (map_mem I (LinearMap.inr E V W) b)

variable {G S : Type*} [Group G]
    {A : Sites G S} {L : G →* Module.End E V} {N : G → Filter G}
    {O : ∀ v, A.D v → Filter (A.D v)} {F : Diagram A L N O}

namespace Extension
variable (T : Extension F) (I : Ideal E)

/-- This is the fibre in degree n+1, when its positive term is on U. -/
abbrev Layer (n : ℕ) := Co E V N (n+1) ×
  (∀ v, Pos (T.U v) (O v) (n+1)) × (∀ v, Co E V (O v) n)

def step (n : ℕ) (a : Co E V N (n+1)) (b : ∀ v, Pos (T.U v) (O v) (n+1))
    (c : ∀ v, Co E V (O v) n) : T.Layer (n+1) :=
  (globalD F (n+1) a,fun v => T.positiveD v (n+1) (b v),
    fun v => res F v (n+1) a - incl (T.U v) (O v) (n+1) (b v) - localD F v n (c v))

/-- The residual map from global and positive cohomology onto local
cohomology is surjective in degree n+1. -/
def Onto (n : ℕ) : Prop :=
  ∀ w : ∀ v, Co E V (O v) (n+1),
    (∀ v, localD F v (n+1) (w v) ∈ multiples I _) →
    ∃ (a : Co E V N (n+1)) (b : ∀ v, Pos (T.U v) (O v) (n+1))
      (c : ∀ v, Co E V (O v) n),
      globalD F (n+1) a ∈ multiples I _ ∧ (∀ v, T.positiveD v (n+1) (b v) ∈ multiples I _) ∧
      ∀ v, w v - (res F v (n+1) a - incl (T.U v) (O v) (n+1) (b v) -
        localD F v n (c v)) ∈ multiples I _

theorem onto_of_vanishing (n : ℕ)
    (loc : ∀ v, Tail.ExactMod I (localD F v n) (localD F v (n+1))) :
    T.Onto I n := by
  intro w hw
  choose c hc using fun v => loc v (w v) (hw v)
  refine ⟨0,0,-c,by rw [map_zero]; exact Submodule.zero_mem _,?_,?_⟩
  · intro v
    rw [Pi.zero_apply,map_zero]
    exact Submodule.zero_mem _
  · intro v
    rw [Pi.zero_apply,Pi.neg_apply,map_zero,map_zero,map_neg,sub_zero,zero_sub,neg_neg]
    exact hc v

theorem layer_mem [Finite E] (n : ℕ) (z : T.Layer n) :
    z ∈ multiples I _ ↔ z.1 ∈ multiples I _ ∧
      (∀ v, z.2.1 v ∈ multiples I _) ∧ ∀ v, z.2.2 v ∈ multiples I _ := by
  rw [pair_mem,pair_mem,fun_mem,fun_mem]

/-- Subtract boundaries to remove the first two components. The
third then represents a local class one degree lower. -/
theorem remove (n : ℕ) (x : T.Layer (n+1)) (a : Co E V N (n+1))
    (b : ∀ v, Pos (T.U v) (O v) (n+1))
    (ha : x.1 - globalD F (n+1) a ∈ multiples I _)
    (hb : ∀ v, x.2.1 v - T.positiveD v (n+1) (b v) ∈ multiples I _)
    (hc : ∀ v, res F v (n+2) x.1 - incl (T.U v) (O v) (n+2) (x.2.1 v) -
      localD F v (n+1) (x.2.2 v) ∈ multiples I _) (v : S) :
    localD F v (n+1) (x.2.2 v -
      (res F v (n+1) a - incl (T.U v) (O v) (n+1) (b v))) ∈ multiples I _ := by
  have hr : res F v (n+2) (globalD F (n+1) a) =
      localD F v (n+1) (res F v (n+1) a) :=
    pull_d L _ (F.loc v) F.mul (F.local_mul v) F.act (F.action v) _ _
  have hi : incl (T.U v) (O v) (n+2) (T.positiveD v (n+1) (b v)) =
      localD F v (n+1) (incl (T.U v) (O v) (n+1) (b v)) := rfl
  have h := Submodule.sub_mem _ (Submodule.sub_mem _
    (map_mem I (res F v (n+2)) ha) (map_mem I (incl (T.U v) (O v) (n+2)) (hb v))) (hc v)
  rw [map_sub,map_sub,hr,hi] at h
  rw [map_sub,map_sub]
  convert h using 1
  abel

set_option maxHeartbeats 650000 in
theorem exact_step [Finite E] {P : Type*} [AddCommGroup P] [Module E P] (n : ℕ)
    (f : P →ₗ[E] T.Layer (n+1)) (d : T.Layer (n+1) →ₗ[E] T.Layer (n+2))
    (before : ∀ a b c, ∃ y, f y = T.step n a b c)
    (after : ∀ x, d x = T.step (n+1) x.1 x.2.1 x.2.2)
    (gl : Tail.ExactMod I (globalD F (n+1)) (globalD F (n+2)))
    (pos : ∀ v, Tail.ExactMod I (T.positiveD v (n+1)) (T.positiveD v (n+2)))
    (surj : T.Onto I n) : Tail.ExactMod I f d := by
  intro x hx
  rw [after] at hx
  obtain ⟨hg,hp,hl⟩ := (T.layer_mem I _ _).mp hx
  obtain ⟨a,ha⟩ := gl x.1 hg
  choose b hb using fun v => pos v (x.2.1 v) (hp v)
  let w := fun v => x.2.2 v - (res F v (n+1) a - incl (T.U v) (O v) (n+1) (b v))
  obtain ⟨a',b',c,ha',hb',hc⟩ := surj w (T.remove I n x a b ha hb hl)
  obtain ⟨y,hy⟩ := before (a+a') (b+b') c
  refine ⟨y,?_⟩
  rw [hy]
  refine (T.layer_mem I _ _).mpr ⟨?_,?_,?_⟩
  · change x.1 - globalD F (n+1) (a+a') ∈ _
    rw [map_add,← sub_sub]
    exact Submodule.sub_mem _ ha ha'
  · intro v
    change x.2.1 v - T.positiveD v (n+1) (b v + b' v) ∈ _
    rw [map_add,← sub_sub]
    exact Submodule.sub_mem _ (hb v) (hb' v)
  · intro v
    change x.2.2 v - (res F v (n+1) (a+a') - incl (T.U v) (O v) (n+1) (b v+b' v) -
      localD F v n (c v)) ∈ _
    rw [map_add,map_add]
    have h := hc v
    dsimp only [w] at h
    convert h using 1
    abel

section DegreeTwo
variable (degree2 : ∀ v, (F.pos v).u2 = values2 (T.U v) (O v))

def fromTwo (a : Co E V N 2) (b : ∀ v, Pos (T.U v) (O v) 2)
    (c : ∀ v, Co E V (O v) 1) : F.Y :=
  ⟨(unpack2 a.val,fun v => unpack2 (b v).val,fun v g => (c v).val (g,PUnit.unit)),by
    refine (F.mem_Y _).mpr ⟨unpack2_lc a.property,?_,?_⟩
    · intro v
      rw [degree2 v]
      exact ⟨unpack2_lc (b v).property.1,fun g h => (b v).property.2 (g,h,PUnit.unit)⟩
    · intro v g
      have ht : Tendsto (fun u : A.D v => ((u,PUnit.unit) : Args (A.D v) 1))
          (O v g) (argFilter (O v) 1 (g,PUnit.unit)) :=
        both tendsto_id (tendsto_pure.mpr (Eventually.of_forall fun _ => rfl))
      exact ht.eventually ((c v).property _)⟩

theorem pack_d2_unpack (L : G →* Module.End E V) (z : Args G 2 → V) :
    pack3 (Bar.d2 L (unpack2 z)) = bar L 2 z := by
  have e : pack2 (unpack2 z) = z := by
    apply funext
    rintro ⟨_,_,⟨⟩⟩
    rfl
  rw [pack_d2,e]

theorem g_fromTwo (a : Co E V N 2) (b : ∀ v, Pos (T.U v) (O v) 2)
    (c : ∀ v, Co E V (O v) 1) :
    T.g (T.fromTwo degree2 a b c) = T.step 1 a b c := by
  apply Prod.ext
  · exact Subtype.ext (pack_d2_unpack L a.val)
  apply Prod.ext
  · exact funext fun v => Subtype.ext (pack_d2_unpack (L.comp (A.loc v)) (b v).val)
  funext v
  apply Subtype.ext
  apply funext
  rintro ⟨g,h,⟨⟩⟩
  change a.val (A.loc v g,A.loc v h,PUnit.unit) - (b v).val (g,h,PUnit.unit) -
    (L (A.loc v g) ((c v).val (h,PUnit.unit)) - (c v).val (g*h,PUnit.unit) +
      (c v).val (g,PUnit.unit)) =
    a.val (A.loc v g,A.loc v h,PUnit.unit) - (b v).val (g,h,PUnit.unit) -
      (L (A.loc v g) ((c v).val (h,PUnit.unit)) -
        ((c v).val (g*h,PUnit.unit) - (c v).val (g,PUnit.unit)))
  abel

end DegreeTwo

/-- Vanishing in degrees at least three, separately for the coefficient
modules on the global group, the local groups and the ordinary lines. -/
structure AboveTwo : Prop where
  gl : ∀ i : ℕ, Tail.ExactMod I (globalD F (i+2)) (globalD F (i+3))
  loc : ∀ v (i : ℕ), Tail.ExactMod I (localD F v (i+2)) (localD F v (i+3))
  pos : ∀ v (i : ℕ), Tail.ExactMod I (T.positiveD v (i+2)) (T.positiveD v (i+3))

theorem hh [Finite E] (cd : T.AboveTwo I) (i : ℕ) : Tail.ExactMod I (T.d i) (T.d (i+1)) :=
  T.exact_step I (i+2) (T.d i) (T.d (i+1))
    (fun a b c => ⟨(a,b,c),rfl⟩) (fun _ => rfl)
    (cd.gl (i+1)) (fun v => cd.pos v (i+1)) (T.onto_of_vanishing I (i+2) (fun v => cd.loc v i))

theorem he [Finite E] (degree2 : ∀ v, (F.pos v).u2 = values2 (T.U v) (O v))
    (cd : T.AboveTwo I) (surj : T.Onto I 1) :
    Tail.ExactMod I T.g (T.d 0) :=
  T.exact_step I 1 T.g (T.d 0)
    (fun a b c => ⟨_,T.g_fromTwo degree2 a b c⟩) (fun _ => rfl)
    (cd.gl 0) (fun v => cd.pos v 0) surj

end Extension
end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.Extension.g_fromTwo
#print axioms Selmer.ContinuousTail.Extension.he
#print axioms Selmer.ContinuousTail.Extension.hh
