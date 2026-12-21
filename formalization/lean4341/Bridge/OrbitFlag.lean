import Bridge.SylowPower
import Bridge.FlagFields

/-!
# The non-split coefficient sequence on a transitive permutation set

A nonzero equivariant vector at every point gives the first map.
Pairing against it and dividing by the weight gives the second.
Rank two and alternation give exactness without choosing a second
basis vector in a Galois-equivariant way.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7700

namespace ECPoints.Global.Weights
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open Selmer Translation
open Function Module Representation

variable {k Γ V X : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
  {μ : Representation k Γ V} {χ : Γ →* k}
  [Fintype X] [MulAction Γ X] (w : X → k)
  (nz : ∀ x, w x ≠ 0) (move : ∀ g : Γ, ∀ x, χ g * w (g⁻¹ • x) = w x)

abbrev permRep (k Γ X : Type) [Field k] [Group Γ] [MulAction Γ X] :=
  permute (trivial k Γ k) X

def weighted : (X → k) →ₗ[k] Module.Dual k (X → k) :=
  LinearMap.mk₂ k (fun y z : X → k => ∑ x, w x * y x * z x)
    (fun y z a => by simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib])
    (fun a y z => by
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a y z => by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib])
    (fun a y z => by
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

omit [MulAction Γ X] in
include nz in
theorem weighted_injective : Injective (weighted w) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro y e
  funext x
  have h : ∑ a, w a * y a * (Pi.single x 1 : X → k) a = 0 :=
    LinearMap.congr_fun e (Pi.single x 1)
  rw [Finset.sum_eq_single x,Pi.single_eq_same,mul_one] at h
  · exact (mul_eq_zero.mp h).resolve_left (nz x)
  · intro a _ ne
    rw [Pi.single_eq_of_ne ne,mul_zero]
  · simp

def perfect [Finite k] : (X → k) ≃ₗ[k] Module.Dual k (X → k) :=
  LinearEquiv.ofBijective (weighted w)
    ⟨weighted_injective w nz,Chase.perfect (weighted w) (weighted_injective w nz)⟩

variable [Finite k]

omit [MulAction Γ X] in
theorem symmetric (x y : X → k) : perfect w nz x y = perfect w nz y x :=
  Finset.sum_congr rfl fun _ _ => by ring

include move in
theorem scale (g : Γ) (y z : X → k) :
    perfect w nz (permRep k Γ X g y) (permRep k Γ X g z) = χ g * perfect w nz y z := by
  change ∑ x, w x * y (g⁻¹ • x) * z (g⁻¹ • x) =
    χ g * (∑ x, w x * y x * z x)
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm g⁻¹)
    (fun x => χ g * (w x * y x * z x)))
  refine Finset.sum_congr rfl fun x _ => ?_
  change w x * y (g⁻¹ • x) * z (g⁻¹ • x) =
    χ g * (w (g⁻¹ • x) * y (g⁻¹ • x) * z (g⁻¹ • x))
  rw [← mul_assoc,← mul_assoc,move]

variable (e : X → V) (hne : ∀ x, e x ≠ 0)
  (he : ∀ g : Γ, ∀ x, μ g (e (g⁻¹ • x)) = e x)
  (B : V ≃ₗ[k] Module.Dual k V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = χ g * B x y)
local infix:25 " ⟶ " => IntertwiningMap

def incl : permRep k Γ X ⟶ permute μ X where
  toFun a x := a x • e x
  map_add' a b := funext fun x => add_smul _ _ _
  map_smul' r a := funext fun x => mul_smul _ _ _
  isIntertwining' g := LinearMap.ext fun a => funext fun x => by
    change a (g⁻¹ • x) • e x = μ g (a (g⁻¹ • x) • e (g⁻¹ • x))
    rw [map_smul,he]

def proj : permute μ X ⟶ permRep k Γ X where
  toFun a x := (w x)⁻¹ * B (e x) (a x)
  map_add' a b := funext fun x => by simp only [Pi.add_apply,map_add,mul_add]
  map_smul' r a := funext fun x => by
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,mul_left_comm]
  isIntertwining' g := LinearMap.ext fun a => funext fun x => by
    change (w x)⁻¹ * B (e x) (μ g (a (g⁻¹ • x))) =
      (w (g⁻¹ • x))⁻¹ * B (e (g⁻¹ • x)) (a (g⁻¹ • x))
    rw [← he g x,sim,← move g x,mul_inv_rev,mul_assoc,
      inv_mul_cancel_left₀ ((Group.isUnit g).map χ).ne_zero]


omit [Fintype X] [Finite k] in
include hne in
theorem injective : Injective (incl e he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  funext x
  have hh : a x • e x = 0 := congrFun h x
  exact (smul_eq_zero.mp hh).resolve_right (hne x)

omit [Fintype X] [Finite k] in
include hne nz in
theorem surjective : Surjective (proj w move e he B sim) := by
  intro f
  have h (x : X) : B (e x) ≠ 0 := by
    intro l
    exact hne x (B.injective (l.trans B.map_zero.symm))
  choose a ha using fun x => LinearMap.surjective_of_ne_zero (h x) (w x * f x)
  refine ⟨a,funext fun x => ?_⟩
  change (w x)⁻¹ * B (e x) (a x) = f x
  rw [ha,inv_mul_cancel_left₀ (nz x)]

omit [Finite k] in
include hne nz in
theorem exact [Finite V] (dim : finrank k V = 2) (alt : ∀ y, B y y = 0) :
    Exact (incl e he) (proj w move e he B sim) := by
  let i := (incl e he).toLinearMap
  let q := (proj w move e he B sim).toLinearMap
  have le : LinearMap.range i ≤ LinearMap.ker q := by
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext x
    change (w x)⁻¹ * B (e x) (a x • e x) = 0
    rw [map_smul,alt,smul_zero,mul_zero]
  have hi : Injective i := injective e hne he
  have hq : Surjective q := surjective w nz move e hne he B sim
  have eq : LinearMap.range i = LinearMap.ker q := by
    apply Submodule.eq_of_le_of_finrank_eq le
    have rank := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hq,finrank_top,Module.finrank_pi,
      Module.finrank_pi_fintype,dim,Finset.sum_const,Finset.card_univ,smul_eq_mul] at rank
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi]
    omega
  intro x
  change x ∈ LinearMap.ker q ↔ x ∈ LinearMap.range i
  rw [eq]

variable [TopologicalSpace Γ]

omit [Finite k] in
include hne nz in
theorem ses [Finite V] (dim : finrank k V = 2) (alt : ∀ y, B y y = 0)
    (lc : IsLocallyConstant (permute μ X)) :
    SES (incl e he) (proj w move e he B sim) :=
  ⟨injective e hne he,exact w nz move e hne he B sim dim alt,
    surjective w nz move e hne he B sim,lc⟩

variable [StarRing k] [TrivialStar k]
  {f : Translation.Form k V} (pair : ∀ x y, B x y = f.pair x y)

omit [TopologicalSpace Γ] in
include pair in
theorem adjoint (a : X → k) (m : X → V) :
    (Diagonal.form X f).pair (incl e he a) m =
      perfect w nz a (proj w move e he B sim m) := by
  change ∑ t, f.pair (a t • e t) (m t) =
    ∑ t, w t * a t * ((w t)⁻¹ * B (e t) (m t))
  apply Finset.sum_congr rfl
  intro t _
  rw [f.smul,pair,mul_comm (w t),mul_assoc,← mul_assoc (w t),mul_inv_cancel₀ (nz t),one_mul]

end ECPoints.Global.Weights

#print axioms ECPoints.Global.Weights.ses
#print axioms ECPoints.Global.Weights.adjoint
