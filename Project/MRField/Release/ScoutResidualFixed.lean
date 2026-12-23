import MRField.Release.ScoutRowKernel

/-!
# The kernel can be tested on a fixed support

At moving places a class in the enlarged kernel is a local
coboundary. On elements of inertia acting trivially its value is
zero. This assertion is invariant under change of mark.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (E : Set (FinPlace B))

def fixedSpace : Submodule k (GK B → H) where
  carrier := {x | primal a id₀ x ∧ ∀ v : Point, site B v ∉ E →
    ∀ g ∈ inertiaAt B v.2, a g = 1 → x g = 0}
  zero_mem' := ⟨⟨IsLocallyConstant.const _,by simp⟩,fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
    refine ⟨⟨hx.1.add hy.1,fun g t => ?_⟩,fun v hv g hg he => ?_⟩
    · simp only [Pi.add_apply,hx.2,hy.2,map_add]
      abel
    · rw [Pi.add_apply,h v hv g hg he,h' v hv g hg he,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,h⟩
    refine ⟨⟨hx.1.comp (fun z => c • z),fun g t => ?_⟩,fun v hv g hg he => ?_⟩
    · simp only [Pi.smul_apply,hx.2,smul_add,map_smul]
    · rw [Pi.smul_apply,h v hv g hg he,smul_zero]

omit [NumberField B] in
theorem zero_conjugate {x : GK B → H} (hx : primal a id₀ x)
    {g t : GK B} (ht : a t = 1) (z : x (MulAut.conj g t) = 0) : x t = 0 := by
  have e := hx.2 (MulAut.conj g t) g
  have one : a (MulAut.conj g t) = 1 := by simp [MulAut.conj_apply,ht]
  rw [z,zero_add,MonoidHom.id_apply,one,MulAut.conj_apply,inv_mul_cancel_right,hx.2] at e
  exact (a g).injective ((add_left_cancel (e.trans (add_zero _).symm)).trans (map_zero _).symm)

variable {J : Finset Point}

theorem fixed_of_constants {x : GK B → H} (hx : primal a id₀ x)
    (off : quiet_outside E J x)
    (atJ : ∀ v : J, ∃ t : H, localize v.val x + cob a v.val t = 0) :
    x ∈ fixedSpace a E := by
  refine ⟨hx,fun v hv g hg htr => ?_⟩
  by_cases mem : site B v ∈ site B '' (J : Set Point)
  · obtain ⟨w,hw,eq⟩ := mem
    obtain ⟨σ,hσ⟩ := exists_conjFrob eq.symm
    have act : a (MulAut.conj σ g) = 1 := by simp [MulAut.conj_apply,htr]
    apply zero_conjugate a hx htr (g := σ)
    obtain ⟨t,ht⟩ := atJ ⟨w,hw⟩
    obtain ⟨u,hu⟩ := inertiaAt_le_decompAt B w.2 ((hσ.inertia g).mp hg)
    have e : x (resK B w.2 u) + (a (resK B w.2 u) t - t) = 0 := congrFun ht u
    rw [hu,act] at e
    change x (MulAut.conj σ g) + (t - t) = 0 at e
    rwa [sub_self,add_zero] at e
  · obtain ⟨σ,hσ⟩ := conjFrob_pointAt B v.2
    exact zero_conjugate a hx htr (g := σ) (off _ hv mem _ ((hσ.inertia _).mp hg))

end MRScout.Residual
#print axioms MRScout.Residual.fixedSpace
#print axioms MRScout.Residual.zero_conjugate
#print axioms MRScout.Residual.fixed_of_constants
