import Bridge.TwoDual
import Mathlib.GroupTheory.Sylow

/-!
# Local Euler defect of a coset power

At every orbit, only require that the stabilizer acts trivially
on the Tate line and through a p-group on the coefficient module.
Thus no general local Euler theorem in dimension above two is needed.

The orbit decomposition is adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, Modularity.Def.SieveUpgrade,
Apache License 2.0. It is used with nontrivial coefficients and
continuous actions of a potentially infinite local group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6800

namespace ECPoints.Global.LocalPermutation
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Function Module Representation MulAction

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) G V} (b : Local.FieldBase p q G)
local notation "k" => ZMod p

/-- Filter the stabilizer representation by trivial lines. -/
theorem unipotent (ht : b.T = trivR k G) (lc : IsLocallyConstant μ)
    (h : ∀ g : G, ∃ n : ℕ, μ (g ^ p ^ n) = 1) : D b.deg μ = 0 := by
  induction d : finrank k V using Nat.strong_induction_on generalizing V with
  | h m ih =>
    cases subsingleton_or_nontrivial V
    · exact both_zero.2 _
    have hp : IsPGroup p (G ⧸ μ.ker) := by
      intro a
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨n,hn⟩ := h g
      refine ⟨n,?_⟩
      change (QuotientGroup.mk' μ.ker g) ^ p ^ n = 1
      rw [← map_pow,← MonoidHom.mem_ker,QuotientGroup.ker_mk']
      exact hn
    obtain ⟨π,hπ⟩ := unipotent_quot (μ := μ) hp le_rfl
    have s := ker_seq lc hπ
    have e := s.dim
    rw [Module.finrank_self,d] at e
    rw [Local.Top.additive b SESUpgrade.assemblyStep s,
      ih _ (by omega) s.left (fun g => by
        obtain ⟨n,hn⟩ := h g
        exact ⟨n,ker_inj s.inj (show g ^ p ^ n ∈ μ.ker from hn)⟩) rfl,
      ← ht,Local.Top.D_T,zero_add]

variable {X : Type} [MulAction G X] [Finite X]

omit [Finite V] in
theorem lc_power (lc : IsLocallyConstant μ)
    (hx : ∀ x : X, IsLocallyConstant (fun g : G => g • x)) :
    IsLocallyConstant (permute μ X) := by
  have j := lc_pi (f := fun g : G => fun x : X => g⁻¹ • x)
    (fun x => (hx x).comp_continuous continuous_inv)
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro g
  filter_upwards [lc g,j g] with l hl e
  exact LinearMap.ext fun _ => funext fun x => by
    rw [permute_apply,permute_apply,hl,congrFun e x]

theorem defect_zero (lc : IsLocallyConstant μ)
    (hx : ∀ x : X, IsLocallyConstant (fun g : G => g • x))
    (h : ∀ x : X, ∀ g : G, g • x = x → b.w g = 1 ∧ ∃ n : ℕ, μ (g ^ p ^ n) = 1) :
    D b.deg (permute μ X) = 0 := by
  classical
  induction n : Nat.card X using Nat.strong_induction_on generalizing X with
  | h m ih =>
    cases isEmpty_or_nonempty X
    · exact both_zero.2 _
    rename_i ne
    let x := ne.some
    let S := stabilizer G x
    have ho : IsOpen (S : Set G) := hx x {x}
    have hrest : D (b.sub S ho).deg (rest μ S) = 0 := by
      apply unipotent (b.sub S ho) _ (lc.comp_continuous continuous_subtype_val)
      · intro g
        obtain ⟨n,hn⟩ := (h x g.val g.property).2
        exact ⟨n,hn⟩
      apply MonoidHom.ext
      intro g
      apply LinearMap.ext
      intro a
      change (b.w g.val).val * a = a
      rw [(h x g.val g.property).1,Units.val_one,one_mul]
    have := b.toBase.compact
    have := S.quotient_finite_of_isOpen ho
    have hZ : D b.deg (permute μ (G ⧸ S)) = 0 := by
      have hz : Finite (Z (rest μ S)) := Local.Top.finiteZ (b.sub S ho)
        (lc.comp_continuous continuous_subtype_val)
      rw [(coset S ho).defect lc,← b.deg_sub S ho,hrest]
    let Y : SubMulAction G X := ⟨(orbit G x)ᶜ,by
      rintro g y hy ⟨a,ha⟩
      exact hy ⟨g⁻¹*a,by dsimp only at ha ⊢; rw [mul_smul,ha,inv_smul_smul]⟩⟩
    let e : ((G ⧸ S) ⊕ Y) ≃ X :=
      (_root_.Equiv.sumCongr (orbitEquivQuotientStabilizer G x).symm (.refl Y)).trans
        (_root_.Equiv.Set.sumCompl _)
    let E : (permute μ X).Equiv ((permute μ (G ⧸ S)).prod (permute μ Y)) :=
      .mk ((LinearEquiv.funCongrLeft k V e).trans (.sumArrowLequivProdArrow ..))
        (fun g => LinearMap.ext fun f => Prod.ext (funext fun a =>
          QuotientGroup.induction_on a fun a =>
            congrArg (μ g ∘ f) (mul_smul g⁻¹ a x).symm) rfl)
    have hn : Nat.card Y < m := by
      rw [← n,← Nat.card_congr e,Nat.card_sum]
      exact Nat.lt_add_of_pos_left Nat.card_pos
    have hy (y : Y) : IsLocallyConstant (fun g : G => g • y) :=
      IsLocallyConstant.desc _ Subtype.val (hx y.val) Subtype.val_injective
    have hz := (coset S ho).lc_permute lc
    have hl := lc_power lc hy
    rw [D_iso _ E,D_prod hz hl (Local.Top.both b hz) (Local.Top.both b hl),
      hZ,zero_add]
    exact ih _ hn hy (fun y g e => h y.val g (congrArg Subtype.val e)) rfl

end ECPoints.Global.LocalPermutation


#print axioms ECPoints.Global.LocalPermutation.defect_zero
