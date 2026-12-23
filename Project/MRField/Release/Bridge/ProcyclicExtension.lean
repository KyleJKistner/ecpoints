import MRField.Release.Selmer.Bar
import MRField.Release.Selmer.Primitive
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# A continuous extension attached to an arbitrary inhomogeneous two-cocycle

The archive uses the differential `L g (b h) - b (g*h) + b g`. We use
the addition of the cocycle in the group product, so a primitive b gives
a section with coordinate -b. No normalization is assumed. This module
does not require a generator, compactness or a trivial action to form
the extension.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ECPoints.Global.Procyclic
open Function Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {k G V : Type} [CommRing k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

/-- Continuous cochain data, with no chosen topology on the coefficient space. -/
structure Cycle (L : G →* Module.End k V) (z : G → G → V) : Prop where
  act : LC₁ (𝓝) L
  lc : LC₂ (𝓝) z
  cocycle : d2 L z = 0

variable {L : G →* Module.End k V} {z : G → G → V} (C : Cycle L z)

namespace Cycle

include C

theorem relation (g h i : G) : L g (z h i) + z g (h*i) = z (g*h) i + z g h := by
  have h := congrFun (congrFun (congrFun C.cocycle g) h) i
  simpa only [d2, Pi.zero_apply, sub_add_eq_add_sub, sub_sub, sub_eq_zero] using h

theorem one_left (g : G) : z 1 g = z 1 1 := by
  simpa only [map_one, Module.End.one_apply, one_mul, add_right_inj] using C.relation 1 1 g

theorem one_right (g : G) : z g 1 = L g (z 1 1) := by
  simpa only [mul_one, add_left_inj] using (C.relation g 1 1).symm

end Cycle

/-- The space of the crossed extension with its own multiplication. -/
def Crossed (_C : Cycle L z) := V × G

namespace Crossed

def mk (a : V) (g : G) : Crossed C := (a,g)
def fst (x : Crossed C) : V := Prod.fst x
def snd (x : Crossed C) : G := Prod.snd x

@[simp] theorem fst_mk (a : V) (g : G) : fst C (mk C a g) = a := rfl
@[simp] theorem snd_mk (a : V) (g : G) : snd C (mk C a g) = g := rfl

instance : Mul (Crossed C) where
  mul x y := mk C (fst C x + L (snd C x) (fst C y) + z (snd C x) (snd C y)) (snd C x * snd C y)

instance : One (Crossed C) := ⟨mk C (-z 1 1) 1⟩

instance : Inv (Crossed C) where
  inv x := mk C (-z 1 1 - L (snd C x)⁻¹ (fst C x) - z (snd C x)⁻¹ (snd C x)) (snd C x)⁻¹

theorem fst_mul (x y : Crossed C) :
    fst C (x*y) = fst C x + L (snd C x) (fst C y) + z (snd C x) (snd C y) := rfl
theorem snd_mul (x y : Crossed C) : snd C (x*y) = snd C x * snd C y := rfl
theorem fst_one : fst C 1 = -z 1 1 := rfl
theorem snd_one : snd C 1 = 1 := rfl

@[ext] theorem ext {x y : Crossed C} (h1 : fst C x = fst C y) (h2 : snd C x = snd C y) :
    x = y := Prod.ext h1 h2

instance : Group (Crossed C) := Group.ofLeftAxioms
  (by
    intro x y w
    apply ext
    · simp only [fst_mul, snd_mul, map_mul, Module.End.mul_apply, map_add]
      have e := C.relation (snd C x) (snd C y) (snd C w)
      rw [eq_sub_iff_add_eq.mpr e]
      abel
    · simp only [snd_mul, mul_assoc])
  (by
    intro x
    apply ext
    · rw [fst_mul, fst_one, snd_one, map_one, Module.End.one_apply, C.one_left (snd C x)]
      abel
    · rw [snd_mul, snd_one, one_mul])
  (by
    intro x
    apply ext
    · rw [fst_mul, fst_one]
      change -z 1 1 - L (snd C x)⁻¹ (fst C x) - z (snd C x)⁻¹ (snd C x)
        + L (snd C x)⁻¹ (fst C x) + z (snd C x)⁻¹ (snd C x) = _
      abel
    · exact inv_mul_cancel (snd C x))

def proj : Crossed C →* G where
  toFun := snd C
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem proj_mk (a : V) (g : G) : proj C (mk C a g) = g := rfl

theorem surjective_proj : Surjective (proj C) := fun g => ⟨mk C 0 g,rfl⟩

theorem mk_mul (a b : V) (g h : G) :
    mk C a g * mk C b h = mk C (a + L g b + z g h) (g*h) := rfl

theorem fst_mul_proj (x y : Crossed C) :
    fst C (x*y) = fst C x + L (proj C x) (fst C y) + z (proj C x) (proj C y) := rfl

theorem mk_fst_proj (x : Crossed C) : mk C (fst C x) (proj C x) = x := rfl

variable [TopologicalSpace V]

instance : TopologicalSpace (Crossed C) := inferInstanceAs (TopologicalSpace (V × G))
instance [T2Space G] [T2Space V] : T2Space (Crossed C) := inferInstanceAs (T2Space (V × G))
instance [CompactSpace G] [CompactSpace V] : CompactSpace (Crossed C) :=
  inferInstanceAs (CompactSpace (V × G))
instance [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace V] :
    TotallyDisconnectedSpace (Crossed C) := inferInstanceAs (TotallyDisconnectedSpace (V × G))

@[fun_prop] theorem continuous_fst : Continuous (fst C) := _root_.continuous_fst
@[fun_prop] theorem continuous_proj : Continuous (proj C) := continuous_snd

@[fun_prop] theorem continuous_mk {X : Type*} [TopologicalSpace X] {a : X → V} {f : X → G}
    (ha : Continuous a) (hf : Continuous f) :
    Continuous (fun x => mk C (a x) (f x)) := ha.prodMk hf

variable [DiscreteTopology V]

include C in
theorem continuous_apply {X : Type*} [TopologicalSpace X] {g : X → G} {v : X → V}
    (hg : Continuous g) (hv : Continuous v) : Continuous (fun x => L (g x) (v x)) := by
  let : TopologicalSpace (Module.End k V) := ⊥
  let : DiscreteTopology (Module.End k V) := ⟨rfl⟩
  have ha : Continuous L := ((IsLocallyConstant.iff_eventually_eq _).mpr C.act).continuous
  exact (continuous_of_discreteTopology (f := fun x : Module.End k V × V => x.1 x.2)).comp
    ((ha.comp hg).prodMk hv)

omit [DiscreteTopology V] in
include C in
theorem continuous_cocycle {X : Type*} [TopologicalSpace X] {g h : X → G}
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun x => z (g x) (h x)) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨U,hU,W,hW,H⟩ := C.lc (g x) (h x)
  exact Filter.mem_of_superset (Filter.inter_mem (hg.continuousAt hU) (hh.continuousAt hW))
    fun y hy => H _ hy.1 _ hy.2

instance [IsTopologicalGroup G] : IsTopologicalGroup (Crossed C) where
  continuous_mul := by
    have h := continuous_proj C
    have k := continuous_fst C
    change Continuous (fun x : Crossed C × Crossed C =>
      mk C (fst C x.1 + L (proj C x.1) (fst C x.2) + z (proj C x.1) (proj C x.2))
        (proj C x.1 * proj C x.2))
    exact continuous_mk C (((k.comp _root_.continuous_fst).add
      (continuous_apply C (h.comp _root_.continuous_fst) (k.comp continuous_snd))).add
        (continuous_cocycle C (h.comp _root_.continuous_fst) (h.comp continuous_snd)))
      ((h.comp _root_.continuous_fst).mul (h.comp continuous_snd))
  continuous_inv := by
    have h := continuous_proj C
    change Continuous (fun x : Crossed C =>
      mk C (-z 1 1 - L (proj C x)⁻¹ (fst C x) - z (proj C x)⁻¹ (proj C x)) (proj C x)⁻¹)
    exact continuous_mk C ((continuous_const.sub
        (continuous_apply C h.inv (continuous_fst C))).sub (continuous_cocycle C h.inv h)) h.inv

end Crossed
end ECPoints.Global.Procyclic

#print axioms ECPoints.Global.Procyclic.Crossed.proj
#print axioms ECPoints.Global.Procyclic.Crossed.instIsTopologicalGroup
