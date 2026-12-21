import Bridge.ProcyclicSamplingEffective

/-!
# Exact effectiveness and localization counts for one exposure

For any admissibility predicate on the attained linear-radical image,
the auxiliary effectiveness fraction is p^(k-a). Requiring all m
independent classes to vanish at width d contributes p^(-d*m) more.
Cross multiplication retains the empty case.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n a k : ℕ) (ξ : GQ →* Cyclic p a) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    {ι : Type*} [Fintype ι] (z : ι → Cycle E p)
    (e : Data E p n ξ k hk T z ≃ Conditions E p (B := Cyclic p a) n k hk T × (ι → Leaf p))
    (he : ∀ g : (level p n).ker,
      e (reads E p n ξ k hk T z g) = (marginal E p n ξ k hk T g,values E p z g.val))

local notation "D₀" => Data E p n ξ k hk T z
local notation "Y₀" => Conditions E p (B := Cyclic p a) n k hk T
local notation "R₀" => reads E p n ξ k hk T z
local notation "Z₀" => allZero E p n ξ k hk T z

variable (R : (pair E p n k T hk).range → Prop) (hka : k ≤ a)

include hka in
theorem count_effective :
    Nat.card {g : D₀ // R (e g).1.1} = p.val ^ (a-k) *
      Nat.card {g : D₀ // R (e g).1.1 ∧ Effective p a k (e g).1.2} := by
  have t : {y : Y₀ // R y.1} ≃ {j : (pair E p n k T hk).range // R j} × Cyclic p a :=
    Equiv.prodSubtypeFstEquivSubtypeProd
  have u : {y : Y₀ // R y.1 ∧ Effective p a k y.2} ≃
      {j : (pair E p n k T hk).range // R j} × {c // Effective p a k c} := Equiv.subtypeProdEquivProd
  rw [model_count E p n ξ k hk T z e (fun y => R y.1),
    model_count E p n ξ k hk T z e (fun y => R y.1 ∧ Effective p a k y.2),
    Nat.card_congr t,Nat.card_congr u,Nat.card_prod,Nat.card_prod,cyclic_card,
    effective_card p a k hka]
  have h : p.val ^ (a-k) * p.val ^ k = p.val ^ a := by
    rw [← pow_add,Nat.sub_add_cancel hka]
  rw [← mul_assoc (p.val ^ (a-k)),mul_left_comm (p.val ^ (a-k)),h]


variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z))

include hp hi hz he hka in
theorem count_effective_zero (d : ℕ)
    (hw : ∀ g : BaseGal p n, R ((pair E p n k T hk).rangeRestrict g) →
      width p (residual E p g.val) = d) :
    Nat.card {g : D₀ // R (e g).1.1} = p.val ^ (a-k + d * Fintype.card ι) *
      Nat.card {g : D₀ // (R (e g).1.1 ∧ Effective p a k (e g).1.2) ∧ (Z₀) g} := by
  rw [count_effective E p n a k ξ hk T z e R hka,
    pow_add p.val (a-k) (d * Fintype.card ι),mul_assoc]
  exact congrArg (p.val ^ (a-k) * ·) (model_ratio E p n ξ k hk T hp hi z hz e he
    (fun y => R y.1 ∧ Effective p a k y.2) d (fun g h => hw (toBase p n g) h.1))


include hp hi hz hka in
theorem two_class_exposure (h₂ : Fintype.card ι = 2)
    (q : Nat.Primes) (hne : q ≠ p) (hq : Ramification.Good E q) (ht : q ∉ T)
    (ontoξ : ∀ b : Cyclic p a, ∃ g ∈ inertia q, ξ (loc q g) = b) :
    ∃ f : D₀ ≃ Y₀ × (ι → Leaf p),
      (∀ g : (level p n).ker, f ((R₀) g) =
        (marginal E p n ξ k hk T g,values E p z g.val)) ∧
      ∀ P : (pair E p n k T hk).range → Prop,
      Nat.card {g : D₀ // P (f g).1.1} = p.val ^ (a-k) *
        Nat.card {g : D₀ // P (f g).1.1 ∧ Effective p a k (f g).1.2} ∧
      ∀ d : ℕ, (∀ g : BaseGal p n, P ((pair E p n k T hk).rangeRestrict g) →
        width p (residual E p g.val) = d) →
      Nat.card {g : D₀ // P (f g).1.1} = p.val ^ (a-k + 2*d) *
        Nat.card {g : D₀ // (P (f g).1.1 ∧ Effective p a k (f g).1.2) ∧ (Z₀) g} := by
  obtain ⟨f,hf⟩ := model E p n ξ k hk T q hne hq ht ontoξ hp hi z hz
  refine ⟨f,hf,fun P => ⟨count_effective E p n a k ξ hk T z f P hka,fun d hw => ?_⟩⟩
  simpa only [h₂,mul_comm d 2] using
    count_effective_zero E p n a k ξ hk T z f hf P hka hp hi hz d hw

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.count_effective
#print axioms ECPoints.Curve.Sampling.count_effective_zero
#print axioms ECPoints.Curve.Sampling.two_class_exposure
