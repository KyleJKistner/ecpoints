import Bridge.ProcyclicSamplingAuxiliary

/-!
# The exact finite single-exposure model

The attained pair is kept intact, so a common subfield does not distort
the tuple law. The product with the auxiliary value requires one inertia
surjectivity witness. These are finite counts, with no assertion of
density among rational primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p


open Record.Kummer
variable (n : ℕ) (ξ : GQ →* B) (k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (q : Nat.Primes) (hne : q ≠ p) (hq : Ramification.Good E q) (ht : q ∉ T)
    (ontoξ : ∀ b : B, ∃ g ∈ inertia q, ξ (loc q g) = b)
    [Fintype ι] (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (z : ι → Cycle E p) (hz : LinearIndependent (ZMod p) (classes E p z))

abbrev Data := Recorded E p (level p n) z (sides p n ξ k hk T)
abbrev Conditions := (pair E p n k T hk).range × B
abbrev reads := qmap E p (level p n) z (sides p n ξ k hk T)
abbrev allZero := zeroTest E p (level p n) z (sides p n ξ k hk T)

local notation "D₀" => Data E p n ξ k hk T z
local notation "Y₀" => Conditions E p (B := B) n k hk T
local notation "R₀" => reads E p n ξ k hk T z
local notation "Z₀" => allZero E p n ξ k hk T z

include hne hq ht ontoξ hp hi hz in
theorem model :
    ∃ e : D₀ ≃ Y₀ × (ι → V), ∀ g : (level p n).ker,
      e ((R₀) g) = (marginal E p n ξ k hk T g,values E p z g.val) := by
  obtain ⟨a,ha⟩ := auxiliary_equiv E p n ξ k hk T q hne hq ht ontoξ
  let b := Equiv.ofBijective (pack E p (level p n) z (sides p n ξ k hk T))
    ⟨pack_injective E p _ z _,pack_surjective E p _ z _ hp hi hz⟩
  refine ⟨b.trans (Equiv.prodCongr a.toEquiv (Equiv.refl _)),fun g => ?_⟩
  exact Prod.ext (ha g) rfl

variable (e : Data E p n ξ k hk T z ≃ Conditions E p (B := B) n k hk T × (ι → Leaf p))
    (he : ∀ g : (level p n).ker,
      e (reads E p n ξ k hk T z g) = (marginal E p n ξ k hk T g,values E p z g.val))
    (P : Conditions E p (B := B) n k hk T → Prop)

theorem model_count :
    Nat.card {g : D₀ // P (e g).1} =
      Nat.card {y : Y₀ // P y} * p.val ^ (2 * Fintype.card ι) := by
  have t : {g : D₀ // P (e g).1} ≃ {x : Y₀ × (ι → V) // P x.1} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr (t.trans Equiv.prodSubtypeFstEquivSubtypeProd),Nat.card_prod,tuple_card]

include hp hi hz he in
theorem model_ratio [Finite B] (d : ℕ)
    (hw : ∀ g : (level p n).ker, P (marginal E p n ξ k hk T g) → width p ((L) g.val) = d) :
    Nat.card {g : D₀ // P (e g).1} = p.val ^ (d * Fintype.card ι) *
      Nat.card {g : D₀ // P (e g).1 ∧ (Z₀) g} := by
  let _ := recorded_finite E p (level p n) z (sides p n ξ k hk T)
  let ψ := sides p n ξ k hk T
  refine width_count E p (level p n) hp hi z hz ψ (R₀) (qmap_onto E p _ z ψ)
    (fun g => P (e g).1) ?_ (action E p _ z ψ) (fun _ _ => rfl)
    (vals E p _ z ψ) (fun _ _ => rfl) d ?_
  · intro u v h h'
    have m : marginal E p n ξ k hk T u = marginal E p n ξ k hk T v :=
      (same_marginal E p n ξ k hk T u v).mpr (Prod.ext (Units.ext h) h')
    rw [he,he,m]
  · intro g hg
    obtain ⟨u,rfl⟩ := qmap_onto E p (level p n) z ψ g
    change P (e ((R₀) u)).1 at hg
    rw [he] at hg
    exact hw u hg


include hp hi hz he in
theorem model_zero [Finite B] (d : ℕ) (hd : d ≤ 2)
    (hw : ∀ g : (level p n).ker, P (marginal E p n ξ k hk T g) → width p ((L) g.val) = d) :
    Nat.card {g : D₀ // P (e g).1 ∧ (Z₀) g} =
      Nat.card {y : Y₀ // P y} * p.val ^ ((2-d) * Fintype.card ι) := by
  apply Nat.mul_left_cancel (pow_pos p.property.pos (d * Fintype.card ι))
  rw [← model_ratio E p n ξ k hk T hp hi z hz e he P d hw,
    model_count E p n ξ k hk T z e P,mul_left_comm (p.val ^ _),← pow_add,
    ← add_mul, Nat.add_sub_of_le hd]

include hne hq ht ontoξ hp hi hz in
theorem single_exposure [Finite B] :
    ∃ e : D₀ ≃ Y₀ × (ι → V),
      (∀ g : (level p n).ker, e ((R₀) g) =
        (marginal E p n ξ k hk T g,values E p z g.val)) ∧
      ∀ (P : Y₀ → Prop) (d : ℕ), d ≤ 2 →
      (∀ g : (level p n).ker, P (marginal E p n ξ k hk T g) → width p ((L) g.val) = d) →
      Nat.card {g : D₀ // P (e g).1} =
        Nat.card {y : Y₀ // P y} * p.val ^ (2 * Fintype.card ι) ∧
      Nat.card {g : D₀ // P (e g).1 ∧ (Z₀) g} =
        Nat.card {y : Y₀ // P y} * p.val ^ ((2-d) * Fintype.card ι) := by
  obtain ⟨f,hf⟩ := model E p n ξ k hk T q hne hq ht ontoξ hp hi z hz
  exact ⟨f,hf,fun A d hd hw => ⟨model_count E p n ξ k hk T z f A,
    model_zero E p n ξ k hk T hp hi z hz f hf A d hd hw⟩⟩

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.model
#print axioms ECPoints.Curve.Sampling.model_count
#print axioms ECPoints.Curve.Sampling.model_ratio
#print axioms ECPoints.Curve.Sampling.model_zero
#print axioms ECPoints.Curve.Sampling.single_exposure
