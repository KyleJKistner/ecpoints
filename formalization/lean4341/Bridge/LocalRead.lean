import Bridge.Transfer
import Bridge.HomTrace

/-!
# Read the local first cohomology as equivariant linear maps

Let N be open normal of index prime to p, acting trivially on V and
on the Tate line. Restriction gives a map from V* to the continuous
additive characters of N. Twisting both sides by the Tate line
allows us to use Kummer theory on the character space.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith.LocalCoh
open Representation Function Module
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {N : Subgroup G} [N.Normal]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) G V}
local notation "k" => ZMod p
local notation "X" => Z (trivR k N)
local notation "W" => Module.Dual k V

/-- Quotient actions written at representatives. -/
structure Twists (μ : Representation k G V) (τ : Representation k G k)
    (N : Subgroup G) [N.Normal] where
  ρ : Representation k (G ⧸ N) (Module.Dual k V)
  ν : Representation k (G ⧸ N) (Z (trivR k N))
  dual : ∀ g : G, ρ (QuotientGroup.mk' N g) = (μ.linHom τ) g
  act : ∀ (g : G) z n, (ν (QuotientGroup.mk' N g) z).val (conjugate g n) = τ g (z.val n)

variable {τ : Representation (ZMod p) G (ZMod p)} (F : Twists μ τ N) (tr : N ≤ μ.ker)

def readings : Z μ →ₗ[k] IntertwiningMap F.ρ F.ν where
  toFun z := ⟨read N tr z,fun t => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N t
    refine LinearMap.ext fun l => Subtype.ext (funext fun n => ?_)
    have he : n = conjugate g (conjugate g⁻¹ n) := by
      apply Subtype.ext
      simp [conjugate,mul_assoc]
    let u := conjugate g⁻¹ n
    change (F.ρ (QuotientGroup.mk' N g) l) (z.val n) =
      (F.ν (QuotientGroup.mk' N g) (read N tr z l)).val n
    rw [he,F.act,F.dual,linHom_apply]
    change τ g (l (μ g⁻¹ (z.val (conjugate g u)))) = τ g (l (z.val u))
    rw [crossed tr,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl⟩
  map_add' a b := IntertwiningMap.ext <| LinearMap.ext fun l =>
    Subtype.ext <| funext fun n => l.map_add (a.val n) (b.val n)
  map_smul' c a := IntertwiningMap.ext <| LinearMap.ext fun l =>
    Subtype.ext <| funext fun n => l.map_smul c (a.val n)

theorem readings_ker (hi : ¬ p ∣ N.index) (lc : IsLocallyConstant μ) :
    LinearMap.ker (readings F tr) = LinearMap.range (delta lc) := by
  ext z
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Probe.average_module μ z.val
      (fun g l => (z.2.2 g l).trans (add_comm ..)) N hi 0 (fun g hg => by
        rw [map_zero,sub_zero]
        refine (Module.forall_dual_apply_eq_zero_iff k (z.val g)).mp fun l => ?_
        have e := DFunLike.congr_fun (LinearMap.mem_ker.mp h) l
        exact congrFun (congrArg Subtype.val e) ⟨g,hg⟩)
    exact ⟨v,Subtype.ext (funext fun g => (hv g).symm)⟩
  · rintro ⟨v,rfl⟩
    refine LinearMap.mem_ker.mpr (IntertwiningMap.ext <| LinearMap.ext fun l =>
      Subtype.ext <| funext fun n => ?_)
    change l (μ n.val v - v) = 0
    rw [MonoidHom.mem_ker.mp (tr n.property),Module.End.one_apply,sub_self,map_zero]

variable [Finite V]

theorem realize (a : IntertwiningMap F.ρ F.ν) :
    ∃ f : N → V, ∀ n l, (l : W) (f n) = (a l).val n := by
  let u (n : N) : Module.Dual k W :=
    { toFun := fun l => (a l).val n
      map_add' x y := by rw [map_add]; rfl
      map_smul' x y := by rw [map_smul]; rfl }
  refine ⟨fun n => (Module.evalEquiv k V).symm (u n),fun n l => ?_⟩
  exact LinearMap.congr_fun ((Module.evalEquiv k V).apply_symm_apply (u n)) l

theorem realizes_lc (a : IntertwiningMap F.ρ F.ν) (f : N → V)
    (h : ∀ n l, (l : W) (f n) = (a l).val n) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro n
  have : Finite W := Finite.of_injective (fun l : W => (l : V → k)) DFunLike.coe_injective
  have e : ∀ᶠ m in 𝓝 n, ∀ l : W, (a l).val m = (a l).val n :=
    Filter.eventually_all.mpr fun l => (IsLocallyConstant.iff_eventually_eq _).mp (a l).property.1 n
  refine e.mono fun m he => (Module.evalEquiv k V).injective (LinearMap.ext fun l => ?_)
  exact (h m l).trans ((he l).trans (h n l).symm)

theorem realizes_act (a : IntertwiningMap F.ρ F.ν) (f : N → V)
    (h : ∀ n l, (l : W) (f n) = (a l).val n) (g : G) (n : N) :
    f (conjugate g n) = μ g (f n) := by
  refine (Module.evalEquiv k V).injective (LinearMap.ext fun l => ?_)
  let u := l.comp (μ g)
  have ht := F.act g (a u) n
  rw [← a.isIntertwining _ _ _ _,← h,← h,F.dual,linHom_apply] at ht
  change τ g (l (μ g (μ g⁻¹ (f (conjugate g n))))) = τ g (l (μ g (f n))) at ht
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at ht
  have e := congrArg (τ g⁻¹) ht
  simp only [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at e
  exact e

variable [IsTopologicalGroup G]

theorem readings_onto (op : IsOpen (N : Set G)) (hi : ¬ p ∣ N.index) :
    Surjective (readings F tr) := by
  intro a
  obtain ⟨f,h⟩ := realize F a
  have add (m n : N) : f (m*n) = f m + f n := by
    refine (Module.evalEquiv k V).injective (LinearMap.ext fun l => ?_)
    change l (f (m*n)) = l (f m + f n)
    rw [map_add,h,h,h,(a l).property.2,add_comm]
    rfl
  obtain ⟨z,hz⟩ := extend op hi f (realizes_lc F a f h) add (realizes_act F a f h)
  refine ⟨z,IntertwiningMap.ext (LinearMap.ext fun l => Subtype.ext (funext fun n => ?_))⟩
  change l (z.val n) = (a l).val n
  rw [hz,h]

end ECPoints.Local.Euler

#print axioms ECPoints.Local.Euler.readings_ker
#print axioms ECPoints.Local.Euler.readings_onto
