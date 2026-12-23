import MRField.Release.Selmer.ContinuousTailBar

/-!
# The continuous Selmer fibre above degree two

For an ordinary place we use the full positive line. A short or silent
condition uses the zero submodule from degree three onward. The shifted
local cochains always use the full coefficient module.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive Boundary ContinuousFibre

variable {E V G S : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group G]
    {A : Sites G S} {L : G →* Module.End E V} {N : G → Filter G}
    {O : ∀ v, A.D v → Filter (A.D v)} {F : Diagram A L N O}

structure Extension (F : Diagram A L N O) where
  U : S → Submodule E V
  stable : ∀ v g x, x ∈ U v → L (A.loc v g) x ∈ U v
  degree3 : ∀ v, (F.pos v).u3 = values3 (U v) (O v)

omit [Group G] in
theorem zero_values3 (N : G → Filter G) :
    (⊥ : Submodule E (G → G → G → V)) = values3 ⊥ N := by
  symm
  apply bot_unique
  intro z h
  exact (Submodule.mem_bot E).mpr (funext fun g => funext fun i =>
    funext fun j => (Submodule.mem_bot E).mp (h.2 g i j))

namespace Extension
variable (T : Extension F)

/-- The fibre in degree i+3. -/
abbrev C (i : ℕ) := Co E V N (i+3) ×
  (∀ v, Pos (T.U v) (O v) (i+3)) × (∀ v, Co E V (O v) (i+2))

section Projectivity
variable [Fintype S] (k : Type*) [Field k] [Algebra k E] [FiniteDimensional k E]
    [Module.Free E V] [Module.Finite E V] [∀ v, Module.Free E (T.U v)]
    [∀ v, Module.Finite E (T.U v)]

include k in
theorem projective (i : ℕ) : Module.Projective E (T.C i) := by
  letI : Module.Projective E (Co E V N (i+3)) := ContinuousTail.projective k N _
  letI : ∀ v, Module.Projective E (Co E V (O v) (i+2)) := fun _ =>
    ContinuousTail.projective k _ _
  letI : ∀ v, Module.Projective E (Pos (T.U v) (O v) (i+3)) := fun v =>
    pos_projective (T.U v) k _ _
  letI : Module.Projective E (∀ v, Pos (T.U v) (O v) (i+3)) :=
    ProjectiveTables.pi_module _
  letI : Module.Projective E (∀ v, Co E V (O v) (i+2)) := ProjectiveTables.pi_module _
  unfold C
  infer_instance

end Projectivity

abbrev globalD (F : Diagram A L N O) (n : ℕ) := ContinuousTail.d L F.mul F.act n
abbrev localD (F : Diagram A L N O) (v : S) (n : ℕ) :=
  ContinuousTail.d (L.comp (A.loc v)) (F.local_mul v) (F.action v) n
abbrev positiveD (v : S) (n : ℕ) :=
  posD (L.comp (A.loc v)) (T.U v) (F.local_mul v) (F.action v) (T.stable v) n
abbrev res (F : Diagram A L N O) (v : S) (n : ℕ) :=
  pull (E := E) (V := V) (A.loc v) (F.loc v) n

/-- The shifted local component is restriction minus the positive
inclusion minus the local differential. -/
def d (i : ℕ) : T.C i →ₗ[E] T.C (i+1) where
  toFun x := (globalD F (i+3) x.1, fun v => T.positiveD v (i+3) (x.2.1 v),
    fun v => res F v (i+3) x.1 - incl (T.U v) (O v) (i+3) (x.2.1 v) -
      localD F v (i+2) (x.2.2 v))
  map_add' x y := by
    apply Prod.ext
    · exact map_add _ _ _
    apply Prod.ext
    · exact funext fun _ => map_add _ _ _
    funext v
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
    abel
  map_smul' r x := by
    apply Prod.ext
    · exact map_smul _ _ _
    apply Prod.ext
    · exact funext fun v => map_smul (T.positiveD v (i+3)) r (x.2.1 v)
    funext v
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,smul_sub,RingHom.id_apply]

theorem zz (i : ℕ) : T.d (i+1) ∘ₗ T.d i = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · exact d_d L F.mul F.act (i+3) x.1
  apply Prod.ext
  · exact funext fun v => posD_posD _ (T.U v) (F.local_mul v) (F.action v)
      (T.stable v) (i+3) (x.2.1 v)
  funext v
  change res F v (i+4) (globalD F (i+3) x.1) -
    incl (T.U v) (O v) (i+4) (T.positiveD v (i+3) (x.2.1 v)) -
    localD F v (i+3) (res F v (i+3) x.1 - incl (T.U v) (O v) (i+3) (x.2.1 v) -
      localD F v (i+2) (x.2.2 v)) = 0
  have hr : res F v (i+4) (globalD F (i+3) x.1) =
      localD F v (i+3) (res F v (i+3) x.1) :=
    pull_d L _ (F.loc v) F.mul (F.local_mul v) F.act (F.action v) _ _
  have hi : incl (T.U v) (O v) (i+4) (T.positiveD v (i+3) (x.2.1 v)) =
      localD F v (i+3) (incl (T.U v) (O v) (i+3) (x.2.1 v)) := rfl
  have hd : localD F v (i+3) (localD F v (i+2) (x.2.2 v)) = 0 :=
    d_d _ _ _ (i+2) _
  rw [hr,hi,map_sub,map_sub,hd,sub_zero,sub_self]

end Extension
end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.Extension.projective
#print axioms Selmer.ContinuousTail.Extension.zz
