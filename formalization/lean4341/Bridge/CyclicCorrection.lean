import Bridge.CyclicComparison

/-!
# Correcting a splitting on the overfield

The correction preserves both mixed differential identities on the
ramification kernel. It matches the transported base primitives on
each inertia group at a chosen embedding over an omitted place.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : ℕ} [Fact p.Prime] {S : Set (FinPlace K)} (hKL : K ≤ L)
local notation "r" => Subgroup.inclusion (GK_antitone hKL)
local notation "T" => upstairs S hKL
variable {z : cycles (tateLine K p) (𝓝)} (t : Outside S z)

structure Adjusted (c : GK L → ZMod p) : Prop where
  lc : LC₁ (𝓝) c
  left : ∀ i ∈ ramKernel (T), ∀ g, s1 (tateLine L p) c i g = z.val ((r) i) ((r) g)
  right : ∀ g i, i ∈ ramKernel (T) → s1 (tateLine L p) c g i = z.val ((r) g) ((r) i)
  agrees : ∀ w (hw : w ∉ (T)) (i : localGal L (pointAt w)),
    i.val ∈ inertia w.resPrime.val → c (resK L (pointAt w) i) = t.raised hKL w hw i

theorem adjust (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) {b : GK L → ZMod p}
    (hb : LC₁ (𝓝) b)
    (db : s1 (tateLine L p) b = fun x y => z.val ((r) x) ((r) y)) :
    ∃ c, Adjusted hKL t c := by
  have hT := upstairs_away S hKL away
  obtain ⟨f,hf,_,fl,fr,matchVal⟩ := ram_correction (T) hT
    (fun w hw => t.discrepancy hKL w b hw) (t.discrepancy_finite hKL b hb db)
    (fun w hw => t.discrepancy_cocycle hKL w b hb db hw)
  refine ⟨b-f,difference_lc hb hf,?_,?_,?_⟩
  · intro i hi g
    have eq : tateLine L p i = 1 := ramKernel_tate (T) p hT hi
    rw [difference_s1,db,Pi.sub_apply,Pi.sub_apply,s1,eq,one_mul,fl i hi]
    abel
  · intro g i hi
    rw [difference_s1,db,Pi.sub_apply,Pi.sub_apply,s1,fr g i hi]
    abel
  intro w hw i hi
  rw [Pi.sub_apply,matchVal w hw i hi,Outside.discrepancy,Pi.sub_apply,
    Function.comp_apply,sub_sub_cancel]

namespace Adjusted
variable {hKL t} {c : GK L → ZMod p} (A : Adjusted hKL t c)
include A

theorem conj (g i : GK L) (hi : i ∈ ramKernel (T))
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) :
    c (MulAut.conj g i) = translate z.val ((r) g) ((r) i) (c i) := by
  have he : tateLine K p ((r) i) = 1 :=
    ramKernel_tate (T) p (upstairs_away S hKL away) hi
  have hj : MulAut.conj g i ∈ ramKernel (T) :=
    Subgroup.Normal.conj_mem (inferInstance : (ramKernel (T)).Normal) i hi g
  exact translate_primitive (r) g i he (A.left _ hj g) (A.right g i hi)

theorem lift_inertia (unram : ramKernel S ≤ GKrel K L) (w : FinPlace L) (hw : w ∉ (T))
    (x : localGal K (pointAt (w.comap (inc hKL))))
    (hx : x.val ∈ inertia (w.comap (inc hKL)).resPrime.val) :
    ∃ j ∈ inertiaGroup w,
      (r) j = MulAut.conj (transporter hKL w) (resK K (pointAt (w.comap (inc hKL))) x) ∧
      c j = translate z.val (transporter hKL w) (resK K (pointAt (w.comap (inc hKL))) x)
        (t.val (w.comap (inc hKL)) hw x) := by
  obtain ⟨_,⟨y,hy,rfl⟩,e⟩ := transport_inertia hKL S unram w hw _ ⟨x,hx,rfl⟩
  have he : transportLocal hKL w y = x := by
    apply resK_injective K _
    apply (MulAut.conj (transporter hKL w)).injective
    rw [← transportLocal_apply]
    exact e
  refine ⟨_,⟨y,hy,rfl⟩,e,?_⟩
  rw [A.agrees w hw y hy,Outside.raised,he]

end Adjusted
end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.adjust
#print axioms ECPoints.Global.Cyclic.Adjusted.lift_inertia
