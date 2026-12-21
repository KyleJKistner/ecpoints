import Bridge.CyclicCorrection

/-!
# Agreement on every conjugate of the omitted inertia groups

Break a global conjugator into an element of the overfield group,
a chosen transporter and an element of the local decomposition group.
The two mixed identities handle the first factor. Local primitivity
handles the third. The correction handles the middle factor.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

namespace Adjusted
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : ℕ} [Fact p.Prime] {S : Set (FinPlace K)} (hKL : K ≤ L)
local notation "r" => Subgroup.inclusion (GK_antitone hKL)
local notation "T" => upstairs S hKL
variable {z : cycles (tateLine K p) (𝓝)} (t : Outside S z)

variable {hKL t} {c : GK L → ZMod p} (A : Adjusted hKL t c)

private theorem conj_hom {G H : Type} [Group G] [Group H] (f : G →* H) (g i : G) :
    f (MulAut.conj g i) = MulAut.conj (f g) (f i) := by
  simp only [MulAut.conj_apply,map_mul,map_inv]

private theorem inertia_conj {v : FinPlace K} (d i : localGal K (pointAt v))
    (hi : i.val ∈ inertia v.resPrime.val) :
    (MulAut.conj d i).val ∈ inertia v.resPrime.val :=
  Subgroup.Normal.conj_mem (inferInstance : (inertia v.resPrime.val).Normal)
    i.val hi d.val

include A

theorem follows (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (unram : ramKernel S ≤ GKrel K L)
    (v : FinPlace K) (hv : v ∉ S) (i : localGal K (pointAt v))
    (hi : i.val ∈ inertia v.resPrime.val) (g : GK K) :
    ∃ j : GK L, (r) j = MulAut.conj g (resK K (pointAt v) i) ∧
      c j = translate z.val g (resK K (pointAt v) i) (t.val v hv i) := by
  obtain ⟨w,rfl,a,d,rfl⟩ := orbit_factor hKL v g
  let x := MulAut.conj d i
  have hx := inertia_conj d i hi
  obtain ⟨j,hj,ej,ec⟩ := A.lift_inertia unram w hv x hx
  have ht := inertiaGroup_le_ramKernel (T) hv hj
  refine ⟨MulAut.conj a j,?_,?_⟩
  · rw [conj_hom,ej,conj_hom,map_mul (MulAut.conj),map_mul (MulAut.conj)]
    rfl
  let q := resK K (pointAt (w.comap (inc hKL)))
  have hχ : tateLine K p (q i) = 1 :=
    ramKernel_tate S p away (inertiaGroup_le_ramKernel S hv ⟨i,hi,rfl⟩)
  have hχx : tateLine K p (q x) = 1 :=
    ramKernel_tate S p away (inertiaGroup_le_ramKernel S hv ⟨x,hx,rfl⟩)
  have he : t.val _ hv x = translate z.val (q d) (q i) (t.val _ hv i) :=
    translate_primitive q d i hχ
      (congrFun (congrFun (t.db _ hv) x) d) (congrFun (congrFun (t.db _ hv) d) i)
  have hd := (mem_cycles.mp z.property).2
  have hdx : MulAut.conj (q d) (q i) = q x := (conj_hom q d i).symm
  have main := translate_mul hd ((r) a * transporter hKL w) (q d) (q i) hχ (t.val _ hv i)
  rw [hdx,← he,translate_mul hd _ _ _ hχx] at main
  rw [A.conj a j ht away,ec,ej]
  exact main.symm

theorem compatible (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (unram : ramKernel S ≤ GKrel K L) : Compatible S hKL z.val c := by
  rintro v hv _ ⟨i,hi,rfl⟩ g
  obtain ⟨a,ha,ea⟩ := A.follows away unram v hv i hi 1
  obtain ⟨j,hj,ej⟩ := A.follows away unram v hv i hi g
  have hχ : tateLine K p (resK K (pointAt v) i) = 1 :=
    ramKernel_tate S p away (inertiaGroup_le_ramKernel S hv ⟨i,hi,rfl⟩)
  simp only [map_one,MulAut.one_apply] at ha
  rw [translate,map_one,one_mul,one_mul,inv_one,mul_one,
    second_identity z (resK K (pointAt v) i),first_identity z (resK K (pointAt v) i),
    hχ,one_mul,add_sub_cancel_right] at ea
  exact ⟨a,j,ha,hj,by rw [ea,ej]⟩

end Adjusted
end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.Adjusted.compatible
