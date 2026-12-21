import Bridge.UnramifiedRank
import Bridge.ProcyclicArchive
import Bridge.GlobalEuler
import Bridge.CompactChase
import Selmer.ArithDualEuler

/-!
# Self-annihilation at each added site in arbitrary dimension

No rank-two condition is imposed. Isotropy uses the degree quotient
for the product of unramified cocycles, even when the coefficient
module is ramified. The half-rank equality uses local Euler at a site
of degree correction zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

namespace ECPoints.Global.UnramifiedCup
open Selmer Primitive Boundary Bar ResidualRows ArithDual
open ScalarRealization
open Function Module Representation ECPoints.Local.Unramified Procyclic
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open scoped Topology

variable {G V : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup V] {I : Subgroup G} {F : G} (Dg : Degree I F)

section General
variable {k : Type} [Field k] [Module k V] {μ : Representation k G V}

include Dg in
theorem factors (a : ECPoints.Local.Unramified.cycles μ I) {g h : G}
    (e : Dg.d g = Dg.d h) : a.val.val g = a.val.val h := by
  have hi : g⁻¹ * h ∈ I := by rw [← Dg.trivial,map_mul,map_inv,e,inv_mul_cancel]
  have eq := cocycle a g (g⁻¹*h)
  rw [mul_inv_cancel_left,vanishes a _ hi,map_zero,zero_add] at eq
  exact eq.symm

variable [Finite k] [StarRing k] [TrivialStar k]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {f : Translation.Form k V} {χ : G →* k} (act : LC₁ (𝓝) μ)
  (K : Conditions χ (𝓝)) (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)

include Dg in
theorem isotropic (x : PlaceH1 μ (𝓝)) (hx : x ∈ classes μ I)
    (y : PlaceH1 μ (𝓝)) (hy : y ∈ classes μ I) : localCup act K s x y = 0 := by
  obtain ⟨a,ha,rfl⟩ := (mem_classes _).mp hx
  obtain ⟨b,hb,rfl⟩ := (mem_classes _).mp hy
  let z := localCycle act s a b
  have h : Factors₂ Dg.d z.val := by
    intro g g' h h' e e'
    change f.pair (a.val g) (μ g (b.val h)) = f.pair (a.val g') (μ g' (b.val h'))
    have ha' : a.val g = a.val g' := factors Dg (μ := μ) ⟨a,ha⟩ e
    have hb' : b.val h = b.val h' := factors Dg (μ := μ) ⟨b,hb⟩ e'
    have ht : b.val (g*h) = b.val (g'*h') :=
      factors Dg (μ := μ) ⟨b,hb⟩ (by rw [map_mul,map_mul,e,e'])
    have hc : b.val g = b.val g' := factors Dg (μ := μ) ⟨b,hb⟩ e
    have hb₁ : b.val (g*h) = μ g (b.val h) + b.val g :=
      cocycle (μ := μ) (I := I) ⟨b,hb⟩ _ _
    have hb₂ : b.val (g'*h') = μ g' (b.val h') + b.val g' :=
      cocycle (μ := μ) (I := I) ⟨b,hb⟩ _ _
    rw [hb₁,hb₂,hc] at ht
    rw [ha',add_right_cancel ht]
  obtain ⟨u,hu,du,_⟩ := (scalar_cycle K.lc (mem_cycles.mp z.property).1
    (mem_cycles.mp z.property).2).unramified Dg h
  exact (K.cls_zero z).mpr ⟨u,hu,du⟩

end General

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Finite V]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {μ : Representation (ZMod p) G V}
  {f : Translation.Form (ZMod p) V} {χ : G →* ZMod p}
  (act : LC₁ (𝓝) μ) (K : Conditions χ (𝓝))
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (b : Local.FieldBase p q G) (agree : ∀ g, χ g = (b.w g).val)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
local notation "k" => ZMod p

include Dg agree pair in
theorem perp (inv : K.H2 →ₗ[k] k) (hi : Injective inv)
    (away : b.deg = 0) (zero : D b.deg μ = 0) (x : PlaceH1 μ (𝓝)) :
    x ∈ classes μ I ↔ ∀ y ∈ classes μ I, inv (localCup act K s x y) = 0 := by
  have lc := (IsLocallyConstant.iff_eventually_eq _).mpr act
  have := first_finite (Local.Top.finiteZ b lc)
  have sim : ∀ g x y, B (μ g x) (μ g y) = b.T g (B x y) := by
    intro g x y
    rw [pair,pair,s,agree]
    rfl
  have eq := local_rank b B sim K.mul act zero
  have e := (Local.Euler.fixedEquiv b B sim lc).finrank_eq.trans
    (Local.Top.top_dim b SESUpgrade.assemblyStep lc).symm
  rw [ker_eq] at e
  rw [away,zero_mul,add_zero,(Local.Tail.comparison K.mul act).finrank_eq,
    ← e,← finrank_classes Dg lc] at eq
  have inj := LocalCup.injective (LocalCup.ofField b) B act K s pair agree
  apply Chase.maximal (post inv (localCup act K s)) _ _ _ eq.le
  · intro u v h
    exact inj (LinearMap.ext fun y => hi (LinearMap.congr_fun h y))
  · intro a ha b hb
    exact (congrArg inv (isotropic Dg act K s a ha b hb)).trans (map_zero inv)

end ECPoints.Global.UnramifiedCup

#print axioms ECPoints.Global.UnramifiedCup.perp
