import Bridge.PowerLocalGeometric
import Bridge.NorthMarkedFields

/-!
# Effective primes in the retained higher-order diagram

Use the same active set as the marked-character profile. Write d+1 for
the character exponent a, and p^k for the inertia-image order. An active
prime is automatically in the support and cannot be in its quiet part.
The result concerns the image in continuous H¹ of the local positive
complex of the actual diagram, for any arithmetic Frobenius lift.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL North Gal
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global.NorthBridge
open Selmer Primitive
open scoped Matrix Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val^(d+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val^(d+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (M : Global.Prime.Marks s)
  (quiet : Set s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (odd : 3 ≤ p.val) (q : Nat.Primes)

local notation "η" => inflated p d χ
local notation "ξ" => Higher.localChar p d χ q
local notation "G" => Higher.diagram E p d hp good K χ lc M quiet

abbrev projected : North.GQ →* Multiplicative (Fin (p.val^(d+1))) :=
  AddMonoidHom.toMultiplicativeRight (η)

variable (active : q ∈ MarkedData.active E p (projected p d χ))
  {k : ℕ} (card : Nat.card (projectedInertia q (inflated p d χ)) = p.val^k)

include active in
theorem active_supported : q ∈ s := by
  obtain ⟨g,hg,hn⟩ := active.2.1
  by_contra hq
  apply hn
  change Multiplicative.ofAdd (χ (.ofMul (π s (North.loc q g)))) = 1
  rw [π_inertia q hq g hg]
  exact congrArg Multiplicative.ofAdd (map_zero χ)

include active card in
theorem active_exponent : 0 < k ∧ k ≤ d+1 := by
  let I := projectedInertia q (η)
  constructor
  · by_contra! h
    have e : Nat.card I = 1 := by rw [show k = 0 by omega,pow_zero] at card; exact card
    let := (Nat.card_eq_one_iff_unique.mp e).1
    obtain ⟨g,hg,hn⟩ := active.2.1
    let y := (η) (.ofMul (North.loc q g))
    have hy : y ∈ I := AddSubgroup.mem_map.mpr ⟨.ofMul g,hg,rfl⟩
    have hz : y = 0 := congrArg Subtype.val (Subsingleton.elim (⟨y,hy⟩ : I) 0)
    exact hn (congrArg Multiplicative.ofAdd hz)
  · have h := Nat.card_le_card_of_injective _ I.subtype_injective
    rw [Nat.card_fin] at h
    exact (Nat.pow_le_pow_iff_right p.property.one_lt).mp (card.symm.le.trans h)

theorem local_label (g : GLoc q) :
    label q (η) g = ((ξ) (.ofMul g)).val := by
  change (χ (.ofMul (π s (North.loc q g)))).val = _
  rw [loc_square]
  rfl

variable (f : GLoc q) (hf : Froben q f)

include active card hf in
theorem active_independent {f' : GLoc q} (hf' : Froben q f') :
    (K.C.u ^ ((ξ) (.ofMul f')).val)^(p.val^k) = 1 ↔
      (K.C.u ^ ((ξ) (.ofMul f)).val)^(p.val^k) = 1 := by
  obtain ⟨hk,hle⟩ := active_exponent E p d χ q active card
  have he : p.val^(d+1) = p.val^(d+1-k) * p.val^k := by rw [← pow_add,Nat.sub_add_cancel hle]
  have hs := Nat.pow_lt_pow_right p.property.one_lt (show d+1-k < d+1 by omega)
  rw [← local_label,← local_label]
  exact frobenius_independent q (η) K.C he (pow_pos p.property.pos _) hs card K.primitive hf hf'

include active in
theorem active_fixed :
    ∃ x, x ≠ 0 ∧ (Tate.rep E p).bar.rho (North.loc q (frob q)) *ᵥ x = x := by
  have hw := active.2.2
  unfold MarkedData.width at hw
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (Curve.localRep E p q (frob q) - 1) ≠ ⊥ by
      intro e
      rw [e] at hw
      simp at hw)
  exact ⟨x,hne,sub_eq_zero.mp (LinearMap.mem_ker.mp hx)⟩

include hquiet odd active card hf in
theorem active_effective :
    Criterion (inertia q) ((G).pos ⟨q,active_supported E p d χ q active⟩)
      ((K.C.u ^ ((ξ) (.ofMul f)).val)^(p.val^k) = 1) := by
  let v : s := ⟨q,active_supported E p d χ q active⟩
  have act : v ∉ quiet := by
    intro h
    exact (MarkedData.quiet_width E p (hquiet v h)).not_gt active.2.2
  have hne : q ≠ p := fun h => active.1 (Or.inl h)
  have hq : Ramification.Good E q := by_contra fun h => active.1 (Or.inr h)
  obtain ⟨hk,hle⟩ := active_exponent E p d χ q active card
  have he : d+1-(d+1-k) = k := by omega
  have hcard : Nat.card (projectedInertia q (η)) = p.val^(d+1-(d+1-k)) := by rw [he,card]
  have h := chart_effective E p d hp good K χ lc M v hne hq (r := d+1-k)
    (by omega) odd hcard (frob q) (froben_frob q) (active_fixed E p d χ q active)
  rw [he,local_label] at h
  rw [Higher.active_residual E p d hp good K χ lc M quiet v act,
    active_independent E p d K χ q active card (frob q) (froben_frob q) hf]
  exact h

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.active_independent
#print axioms ECPoints.PowerLocal.active_effective
