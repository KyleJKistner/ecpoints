import Bridge.PowerReplacementLocal
import Bridge.PowerStage

/-!
# A single quiet prime realizes any system of labels

Given any continuous character α, assign the final Frobenius values on
a finite set B. A new global character β realizes them with the same
inertia as α away from a single fresh prime. Its new inertia image
is full and its active set is unchanged. No surjectivity is required
of the initial α.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (d : ℕ) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
variable (B : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val^(d+1))))
variable (α : GQ →* Multiplicative (ZMod (p.val^(d+1))))
  (q : Nat.Primes) (β : GQ →* Multiplicative (ZMod (p.val^(d+1))))
open MarkedData

def shift (i : B) : (C) := z i / α (Frob i.val)

/-- The prescribed labels are the final values, not increments. -/
structure Realized : Prop where
  constant : IsLocallyConstant α
  old : ∀ g ∈ inertia q, α (North.loc q g) = 1
  auxiliary : Auxiliary E p d B (shift p d B z α) q (β / α)

include odd hi in
theorem frequently_realized_at (lcα : IsLocallyConstant α) (n : ℕ) (hd : d ≤ n) :
    ∃ᶠ v : Nat.Primes in cofinite, p.val ^ (n+1) ∣ v.val-1 ∧
      ∃ γ : GQ →* (C), Realized E p d B z α v γ := by
  apply ((frequently_auxiliary_at E p d odd hi B (shift p d B z α) n hd).and_eventually
    (unramified_eventually α lcα)).mono
  rintro v ⟨⟨hs,ψ,hψ⟩,hu⟩
  exact ⟨hs,ψ*α,lcα,hu,by rw [mul_div_cancel_right]; exact hψ⟩

include odd hi in
theorem frequently_realized (lcα : IsLocallyConstant α) :
    ∃ᶠ v : Nat.Primes in cofinite, ∃ γ : GQ →* (C), Realized E p d B z α v γ :=
  (frequently_realized_at E p d odd hi B z α lcα d le_rfl).mono (fun _ h => h.2)

include odd hi in
theorem realize_away (lcα : IsLocallyConstant α) (R : Set Nat.Primes) (hR : R.Finite) :
    ∃ v ∉ R, ∃ γ : GQ →* (C), Realized E p d B z α v γ := by
  have h : ∀ᶠ v : Nat.Primes in cofinite, v ∉ R := hR.compl_mem_cofinite
  obtain ⟨v,⟨γ,hγ⟩,hv⟩ := ((frequently_realized E p d odd hi B z α lcα).and_eventually h).exists
  exact ⟨v,hv,γ,hγ⟩

namespace Realized
variable {E p d B z α q β} (R : Realized E p d B z α q β)
include R

theorem lc : IsLocallyConstant β := by
  have h := R.auxiliary.constant.prodMk R.constant
  have h' : IsLocallyConstant ((β / α) * α) := h.comp (fun x => x.1 * x.2)
  rwa [div_mul_cancel] at h'

theorem inertia_same {v : Nat.Primes} (hv : v ≠ q) (g : GLoc v) (hg : g ∈ inertia v) :
    β (North.loc v g) = α (North.loc v g) :=
  div_eq_one.mp (R.auxiliary.away v hv g hg)

theorem inertia_image {v : Nat.Primes} (hv : v ≠ q) :
    inertiaImage p d β v = inertiaImage p d α v := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,(R.inertia_same hv g hg).symm⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,R.inertia_same hv g hg⟩

theorem full (x : (C)) : ∃ g ∈ inertia q, β (North.loc q g) = x := by
  obtain ⟨g,hg,e⟩ := R.auxiliary.full x
  rw [MonoidHom.div_apply,R.old g hg,div_one] at e
  exact ⟨g,hg,e⟩

theorem full_image : inertiaImage p d β q = ⊤ := by
  apply top_unique
  intro x _
  exact R.full x

theorem onto : Function.Surjective β := by
  intro x
  obtain ⟨g,_,e⟩ := R.full x
  exact ⟨North.loc q g,e⟩

theorem active_eq : active E p β = active E p α := by
  ext v
  by_cases e : v = q
  · subst v
    have hw := quiet_width E p R.auxiliary.quiet
    exact iff_of_false (fun h => hw.not_gt h.2.2) (fun h => hw.not_gt h.2.2)
  have h : ramified v β ↔ ramified v α := by
    unfold ramified
    apply exists_congr
    intro g
    apply and_congr_right
    intro hg
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,R.inertia_same e _ hg]
  simp only [active,Set.mem_ofPred_eq,h]

theorem frob_value (i : B) : β (Frob i.val) = z i := by
  have h := R.auxiliary.value i
  rw [MonoidHom.div_apply,shift] at h
  exact div_left_inj.mp h

theorem local_eq (i : B) : β.comp (North.loc i.val) = withLabel i.val (z i) α := by
  apply withLabel_unique _ _ _ R.constant _ (R.lc.comp_continuous (continuous_loc _))
  · exact R.inertia_same (fun e => R.auxiliary.fresh (e ▸ i.property))
  · exact R.frob_value i

end Realized
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.realize_away
#print axioms ECPoints.PowerLocal.Replacement.Realized.inertia_image
#print axioms ECPoints.PowerLocal.Replacement.Realized.full_image
#print axioms ECPoints.PowerLocal.Replacement.Realized.active_eq
#print axioms ECPoints.PowerLocal.Replacement.Realized.local_eq
