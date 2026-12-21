import Bridge.PrimeMarkedOrder
import Bridge.ProcyclicRadical

/-!
# The exact auxiliary Kummer recording on restricted ramification

We record one p-th root of every old or marked prime, and primitive
roots of unity of orders p and the two marked primes. Their common
pointwise stabilizer is already normal. This uses no auxiliary primes
outside the given support and adds no other prescribed coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

variable (p) (M : Marks s) (old : Finset s)

abbrev selected (v : s) : Prop := v ∈ old ∨ v = M.q₀ ∨ v = M.q₁

abbrev radical (p q : Nat.Primes) := CFT.Kummer.root p.val (primeUnit q)

def kernel : Subgroup (GK Bottom) :=
  rootStabilizer Bottom (tateRoot p.val) ⊓
  rootStabilizer Bottom (tateRoot M.q₀.val.val) ⊓
  rootStabilizer Bottom (tateRoot M.q₁.val.val) ⊓
  ⨅ v : {v // selected M old v}, rootStabilizer Bottom (radical p v.val.val)

lemma mem_kernel (g : GK Bottom) :
    g ∈ kernel p M old ↔
      ((g.val (tateRoot p.val) = tateRoot p.val ∧
        g.val (tateRoot M.q₀.val.val) = tateRoot M.q₀.val.val) ∧
        g.val (tateRoot M.q₁.val.val) = tateRoot M.q₁.val.val) ∧
      ∀ v : {v // selected M old v}, g.val (radical p v.val.val) = radical p v.val.val := by
  simp only [kernel,Subgroup.mem_inf,Subgroup.mem_iInf]
  rfl

private theorem conj_of_root {n : ℕ} [NeZero n] (g h : GQ) (x : qbar)
    (he : g (tateRoot n) = tateRoot n) (hx : g x = x)
    (hne : x ≠ 0) (fix : h⁻¹ (x ^ n) = x ^ n) : (h*g*h⁻¹) x = x := by
  have ht : (h⁻¹ x / x) ^ n = 1 := by
    rw [div_pow,← map_pow,fix,div_self (pow_ne_zero n hne)]
  have z : g (h⁻¹ x / x) = h⁻¹ x / x :=
    CFT.Kummer.fixed_pow_one (isPrimitiveRoot_tateRoot n) g.toRingEquiv.toRingHom he ht
  rw [map_div₀,hx,div_left_inj' hne] at z
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,z,← AlgEquiv.mul_apply,mul_inv_cancel]
  rfl

private theorem conj_of_mu (q : Nat.Primes) (g h : GQ)
    (he : g (tateRoot q.val) = tateRoot q.val) :
    (h*g*h⁻¹) (tateRoot q.val) = tateRoot q.val :=
  conj_of_root g h _ he he (tateRoot_ne_zero _) (by rw [tateRoot_pow,map_one])

instance normal : (kernel p M old).Normal where
  conj_mem g hg h := by
    obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,hr⟩ := (mem_kernel p M old g).mp hg
    apply (mem_kernel p M old _).mpr
    refine ⟨⟨⟨conj_of_mu p g.val h.val h₀,conj_of_mu M.q₀.val _ h.val h₁⟩,
      conj_of_mu M.q₁.val _ h.val h₂⟩,fun v => ?_⟩
    exact conj_of_root g.val h.val _ h₀ (hr v) (CFT.Kummer.root_ne _)
      (by rw [radical,root_prime,map_natCast])

theorem open_kernel_aux [Finite s] : IsOpen (kernel p M old : Set (GK Bottom)) := by
  simp only [kernel,Subgroup.coe_inf,Subgroup.coe_iInf]
  exact (((rootStabilizer_open _ _).inter (rootStabilizer_open _ _)).inter
    (rootStabilizer_open _ _)).inter (isOpen_iInter_of_finite fun _ => rootStabilizer_open _ _)

abbrev Auxiliary := GK Bottom ⧸ kernel p M old

instance discrete [Finite s] : DiscreteTopology (Auxiliary p M old) :=
  QuotientGroup.discreteTopology (open_kernel_aux p M old)

instance finite_aux [Finite s] : Finite (Auxiliary p M old) := finite_of_compact_of_discrete

variable {p}

lemma away_val (v : FinPlace Bottom) (hn : ¬v.resPrime.val ∣ q.val) :
    valuation v (primeUnit q) = 0 := by
  rw [valuation_iff,neg_zero,zpow_zero]
  have h := abv_finPlace Bottom (pointAt v) (primeUnit q).val
  rw [finPlace_pointAt] at h
  refine h.trans ?_
  change ‖pointAt v (inclAlg Bottom (q.val : Bottom))‖ = 1
  rw [map_natCast,map_natCast]
  exact North.norm_nat_unit v.resPrime hn

lemma ram_mu (hp : p ∈ s) :
    ramKernel (supQ s) ≤ rootStabilizer Bottom (tateRoot p.val) := by
  intro g hg
  have h : (modCyc p g.val).val = 1 :=
    MonoidHom.mem_ker.mp (ramKernel_tate (supQ s) p (Detection.away hp) hg)
  change g.val (tateChar p 1) = tateChar p 1
  rw [gal_tateChar,h,one_mul]

lemma ram_radical (hp : p ∈ s) (v : s) :
    ramKernel (supQ s) ≤ rootStabilizer Bottom (radical p v.val) :=
  fixed_root (supQ s) (Detection.away hp) (u := primeUnit v.val)
    (fun w hw => by rw [away_val w (Detection.away v.property w hw)]; exact dvd_zero _)
    (CFT.Kummer.root_pow _)

lemma ram_le (hp : p ∈ s) : ramKernel (supQ s) ≤ kernel p M old :=
  le_inf (le_inf (le_inf (ram_mu hp) (ram_mu M.q₀.property)) (ram_mu M.q₁.property))
    (le_iInf fun v => ram_radical hp v.val)

def auxiliary (hp : p ∈ s) : GKS (supQ s) →* Auxiliary p M old :=
  QuotientGroup.lift (ramKernel (supQ s)) (QuotientGroup.mk' (kernel p M old))
    (by rw [QuotientGroup.ker_mk']; exact ram_le M old hp)

lemma auxiliary_lc [Finite s] (hp : p ∈ s) : LC₁ (𝓝) (auxiliary M old hp) := by
  have h : Continuous (auxiliary M old hp) :=
    (QuotientGroup.isQuotientMap_mk (ramKernel (supQ s))).continuous_iff.mpr
      (show Continuous (QuotientGroup.mk' (kernel p M old)) from QuotientGroup.continuous_mk)
  exact (IsLocallyConstant.iff_eventually_eq _).mp ((IsLocallyConstant.iff_continuous _).mpr h)

lemma auxiliary_ker (hp : p ∈ s) :
    (quotient (auxiliary M old hp)).ker = kernel p M old :=
  QuotientGroup.ker_mk' _

end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.normal
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.auxiliary
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.auxiliary_lc
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.auxiliary_ker
