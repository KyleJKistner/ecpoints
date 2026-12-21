import Bridge.RowAdjoint
import Bridge.CompactChase

/-!
# Scalar-weighted symmetric coefficients in the archive's skew API

For a perfect coefficient form B, work inside the two copies paired by
B(x₁,y₂) − B(y₁,x₂). The cross term realizes the ordinary B cup. This
permits symmetric B without claiming a skew structure on its module.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace ECPoints.Global.Hyper
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization.Compact Subcomplex
open Function Module Representation
open scoped Topology

variable {k V Γ S : Type} [Field k] [AddCommGroup V] [Module k V]
  (B : V ≃ₗ[k] Module.Dual k V)

def pairing : (V × V) →ₗ[k] Module.Dual k (V × V) :=
  LinearMap.mk₂ k (fun x y : V × V => B x.1 y.2 - B y.1 x.2)
    (fun x y z => by simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]; abel)
    (fun a x y => by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_sub])
    (fun x y z => by simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]; abel)
    (fun a x y => by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_sub])

theorem pairing_injective [Finite V] : Injective (pairing B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  apply Prod.ext
  · apply B.injective
    rw [Prod.fst_zero,map_zero]
    refine LinearMap.ext fun y => ?_
    have h : B x.1 y - B 0 x.2 = 0 := LinearMap.congr_fun e (0,y)
    rw [map_zero,LinearMap.zero_apply,sub_zero] at h
    exact h
  · apply Chase.transpose B.toLinearMap B.injective
    rw [Prod.snd_zero,map_zero]
    refine LinearMap.ext fun y => ?_
    have h : B x.1 0 - B y x.2 = 0 := LinearMap.congr_fun e (y,0)
    rw [map_zero,zero_sub,neg_eq_zero] at h
    exact h

def perfect [Finite V] : (V × V) ≃ₗ[k] Module.Dual k (V × V) :=
  LinearEquiv.ofBijective (pairing B)
    ⟨pairing_injective B,Chase.perfect (pairing B) (pairing_injective B)⟩

variable [StarRing k] [TrivialStar k]

def form : Translation.Form k (V × V) where
  pair x y := pairing B x y
  add x y z := LinearMap.congr_fun (map_add (pairing B) x y) z
  smul r x y := LinearMap.congr_fun (map_smul (pairing B) r x) y
  skew x y := by rw [star_trivial]; exact (neg_sub _ _).symm

theorem agrees [Finite V] (x y : V × V) : perfect B x y = (form B).pair x y := rfl

variable [Group Γ] {μ : Representation k Γ V} {χ : Γ →* k}
  (sim : ∀ g x y, B (μ g x) (μ g y) = χ g * B x y)

include sim in
theorem scale (g : Γ) (x y : V × V) :
    (form B).pair (μ.prod μ g x) (μ.prod μ g y) = χ g * (form B).pair x y := by
  change B (μ g x.1) (μ g y.2) - B (μ g y.1) (μ g x.2) =
    χ g * (B x.1 y.2 - B y.1 x.2)
  rw [sim,sim,mul_sub]

abbrev left (μ : Representation k Γ V) := IntertwiningMap.inl k μ μ
abbrev right (μ : Representation k Γ V) := IntertwiningMap.inr k μ μ
abbrev first (μ : Representation k Γ V) := IntertwiningMap.fst k μ μ
abbrev second (μ : Representation k Γ V) := IntertwiningMap.snd k μ μ

theorem cross (x : V) (y : V × V) : (form B).pair (x,0) y = B x y.2 := by
  change B x y.2 - B y.1 0 = _
  rw [map_zero,sub_zero]

theorem proj_adj (μ : Representation k Γ V) (x y : V × V) :
    (form B).pair (((left μ).comp (first μ)) x) y =
    (form B).pair x (((right μ).comp (second μ)) y) := by
  change B x.1 y.2 - B y.1 0 = B x.1 y.2 - B 0 x.2
  rw [map_zero,map_zero,LinearMap.zero_apply]

variable [TopologicalSpace Γ] {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  (G : Diagram A μ (𝓝) (fun _ => 𝓝)) {tr : A.Top k →ₗ[k] k}
  (kill : Descends A χ tr (𝓝) (fun _ => 𝓝))

def doubled : Diagram A (μ.prod μ) (𝓝) (fun _ => 𝓝) where
  mul := G.mul
  local_mul := G.local_mul
  loc := G.loc
  act := fun g => (G.act g).mono fun h e => by
    change μ h = μ g at e
    apply LinearMap.ext
    intro x
    change (μ h x.1,μ h x.2) = (μ g x.1,μ g x.2)
    rw [e]
  pos := fun _ => Positive.silent _ _


abbrev adj := localAdjoint (doubled G).action kill (scale B sim)

def localPairing : LocalH1 A μ (fun _ => 𝓝) →ₗ[k] LocalH1 A μ (fun _ => 𝓝) →ₗ[k] k where
  toFun x := (adj B sim G kill (Row.onLocal A (left μ) x)).comp (Row.onLocal A (right μ))
  map_add' x y := by rw [map_add,map_add,LinearMap.add_comp]
  map_smul' r x := by rw [map_smul,map_smul,LinearMap.smul_comp]; rfl

theorem local_apply (x y : LocalH1 A μ (fun _ => 𝓝)) :
    localPairing B sim G kill x y =
      adj B sim G kill (Row.onLocal A (left μ) x) (Row.onLocal A (right μ) y) := rfl

theorem local_absorb (x : LocalH1 A μ (fun _ => 𝓝))
    (y : LocalH1 A (μ.prod μ) (fun _ => 𝓝)) :
    adj B sim G kill (Row.onLocal A (left μ) x) y =
      localPairing B sim G kill x (Row.onLocal A (second μ) y) := by
  have h := Row.local_adj (doubled G) (doubled G) (scale B sim) (scale B sim) kill
    ((left μ).comp (first μ)) ((right μ).comp (second μ)) (proj_adj B μ)
    (Row.onLocal A (left μ) x) y
  rw [Row.local_comp,Row.local_comp,Row.local_split (left μ) (first μ) (fun _ => rfl)] at h
  exact h

theorem local_injective (hp : Injective (adj B sim G kill)) :
    Injective (localPairing B sim G kill) := by
  intro x y h
  have e : Row.onLocal A (left μ) x = Row.onLocal A (left μ) y := by
    apply hp
    exact LinearMap.ext fun z => by rw [local_absorb,local_absorb,h]
  have he (z : LocalH1 A μ (fun _ => 𝓝)) :=
    Row.local_split (left μ) (first μ) (fun _ => rfl) z
  exact (he x).symm.trans ((congrArg (Row.onLocal A (first μ)) e).trans (he y))

theorem local_isotropic (x : LocalH1 A μ (fun _ => 𝓝))
    (hx : x ∈ LinearMap.ker (connecting G))
    (y : LocalH1 A μ (fun _ => 𝓝)) (hy : y ∈ LinearMap.ker (connecting G)) :
    localPairing B sim G kill x y = 0 := by
  refine connecting_isotropic (doubled G) (scale B sim) kill
    (Row.onLocal A (left μ) x) ?_ (Row.onLocal A (right μ) y) ?_
  · rw [LinearMap.mem_ker,← Row.connects G (doubled G),LinearMap.mem_ker.mp hx,map_zero]
  · rw [LinearMap.mem_ker,← Row.connects G (doubled G),LinearMap.mem_ker.mp hy,map_zero]

end ECPoints.Global.Hyper

#print axioms ECPoints.Global.Hyper.local_injective
#print axioms ECPoints.Global.Hyper.local_isotropic
