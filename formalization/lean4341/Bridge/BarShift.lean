import Bridge.BarFactors
import OAI.NumberTheory.Transcendence.Modularity.Def.LocalShapiro

/-!
# Killing one continuous cocycle by a finite coefficient embedding

The insertion operator β(t)(x) = ρ(x) z(x⁻¹,t) is locally constant.
Its first variable x can be read on one finite coset space, giving the
diagonal embedding into OAI's permuted representation. The formula is
proved on the archived recursive bar differential in every degree.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ECPoints.Global.Tables

open Filter Function Representation
open Selmer Primitive ContinuousTail
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
open scoped Topology
attribute [local instance] topology compact

variable {G k L M N : Type} [Group G] [Field k]
  [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module k L] [Module k M] [Module k N]
  {ℓ : Representation k G L} {μ : Representation k G M} {ν : Representation k G N}
local infix:25 " ⟶ " => IntertwiningMap

/-- Naturality for arbitrary linear coefficient maps. -/
theorem internal_post (f : M →ₗ[k] N) (n : ℕ) (a : Args G n → M) (g : G) (t : Args G n) :
    internal n (f ∘ a) g t = f (internal n a g t) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change f (a (g*t.1,t.2)) - internal n (f ∘ fun u => a (g,u)) t.1 t.2 =
      f (a (g*t.1,t.2) - internal n (fun u => a (g,u)) t.1 t.2)
    rw [ih,map_sub]

theorem bar_post (f : μ ⟶ ν) (n : ℕ) (a : Args G n → M) :
    bar ν n (f ∘ a) = f ∘ bar μ n a := by
  funext t
  change ν t.1 (f (a t.2)) - internal n (f.toLinearMap ∘ a) t.1 t.2 =
    f (μ t.1 (a t.2) - internal n a t.1 t.2)
  rw [internal_post,map_sub,act]
  rfl

/-- Coefficientwise evaluation of the internal faces. -/
theorem internal_apply {X : Type} (n : ℕ) (a : Args G n → X → M) (g : G)
    (t : Args G n) (x : X) :
    (internal n a g t) x = internal n (fun s => a s x) g t := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change a (g*t.1,t.2) x - internal n (fun u => a (g,u)) t.1 t.2 x =
      a (g*t.1,t.2) x - internal n (fun u => a (g,u) x) t.1 t.2
    rw [ih]

theorem insertion (n : ℕ) (z : Args G (n+1) → M) (hz : bar μ (n+1) z = 0)
    (x g : G) (t : Args G n) :
    μ g (μ (g⁻¹*x) (z ((g⁻¹*x)⁻¹,t))) -
      internal n (fun a => μ x (z (x⁻¹,a))) g t = z (g,t) := by
  have hx : μ x⁻¹ (z (g,t)) - (z (x⁻¹*g,t) - internal n (fun a => z (x⁻¹,a)) g t) =
      0 := congrFun hz (x⁻¹,g,t)
  have e := congrArg (μ x) (sub_eq_zero.mp hx)
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,map_sub] at e
  change z (g,t) = _ at e
  rw [mul_inv_rev,inv_inv,← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]
  change μ x (z (x⁻¹*g,t)) - internal n (μ x ∘ fun a => z (x⁻¹,a)) g t = _
  rw [internal_post,e]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A single finite overmodule kills the given continuous class, without
passing to cohomology of a finite quotient. -/
theorem efface (lc : IsLocallyConstant μ) (n : ℕ)
    (z : Co k M (𝓝 : G → Filter G) (n+1)) (hz : bar μ (n+1) z.val = 0) :
    ∃ U : OpenNormalSubgroup G,
      ∃ b : Co k ((G ⧸ U.toSubgroup) → M) (𝓝 : G → Filter G) n,
        bar (permute μ (G ⧸ U.toSubgroup)) n b.val =
          (diag μ (G ⧸ U.toSubgroup)) ∘ z.val := by
  have lz : IsLocallyConstant (z.val : G × Args G n → M) := by
    have h : LC₁ (argFilter (𝓝) (n+1)) z.val := z.property
    rw (occs := .pos [1]) [filters] at h
    exact (IsLocallyConstant.iff_eventually_eq _).mpr h
  let F (a : G × Args G n) := μ a.1 (z.val (a.1⁻¹,a.2))
  have hF : IsLocallyConstant F :=
    (lc.comp_continuous continuous_fst).comp₂
      (lz.comp_continuous (continuous_fst.inv.prodMk continuous_snd)) (fun a y => a y)
  obtain ⟨U,hU⟩ := lc_quotient_first hF
  let X := G ⧸ U.toSubgroup
  have : Finite X := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let b (t : Args G n) (x : X) := F (Quotient.out x,t)
  have hb : IsLocallyConstant b :=
    lc_pi fun x => hF.comp_continuous (continuous_const.prodMk continuous_id')
  have c : LC₁ (argFilter (𝓝) n) b := by
    rw [filters]
    exact (IsLocallyConstant.iff_eventually_eq _).mp hb
  have e (x : G) (t : Args G n) : b t (x : X) = μ x (z.val (x⁻¹,t)) :=
    hU _ x (Quotient.out_eq (x : X)) t
  refine ⟨U,⟨b,c⟩,?_⟩
  funext ⟨g,t⟩ x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  change μ g (b t ((g⁻¹*x : G) : X)) - internal n b g t (x : X) = z.val (g,t)
  rw [e,internal_apply,funext (fun a => e x a)]
  exact insertion n z.val hz x g t

end ECPoints.Global.Tables

#print axioms ECPoints.Global.Tables.efface
