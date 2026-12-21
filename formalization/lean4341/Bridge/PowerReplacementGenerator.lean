import Bridge.PowerReplacementBatch

/-!
# Single-prime factors from cyclic inertia directions

The generator of the residue-field units is a parameter. Thus the
construction works with either the conductor sample's chosen generator
or the value of the cyclotomic character on the fixed tame generator.
The normalization lemma identifies it with any supplied residue map
having the required generator value.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 120000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p


structure Orientation where
  gen : ∀ q : Nat.Primes, (ZMod q.val)ˣ
  spans : ∀ q x, x ∈ Subgroup.zpowers (gen q)

namespace Orientation

def north : Orientation where
  gen q := North.cycl₁ q (North.loc q (North.tau q))
  spans q x := by
    let u := North.cycl₁ q (North.loc q (North.tau q))
    have card : orderOf u = q.val - 1 :=
      (IsPrimitiveRoot.coe_units_iff.mp (primitive_cycl₁_tau q)).eq_orderOf.symm
    have top : Subgroup.zpowers u = ⊤ := by
      apply (Subgroup.card_eq_iff_eq_top _).mp
      rw [Nat.card_zpowers,card,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
        Nat.totient_prime q.property]
    exact top.ge (Subgroup.mem_top x)

variable (D : Orientation) (q : Nat.Primes)

theorem order : orderOf (D.gen q) = q.val - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (D.spans q),Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime q.property]

variable {G : Type*} [CommGroup G] (t : G) (ok : orderOf t ∣ q.val - 1)

def direct (ok : orderOf t ∣ q.val - 1) : (ZMod q.val)ˣ →* G :=
  monoidHomOfForallMemZpowers (D.spans q) (show orderOf t ∣ orderOf (D.gen q) by rw [D.order]; exact ok)

theorem direct_apply : D.direct q t ok (D.gen q) = t :=
  monoidHomOfForallMemZpowers_apply_gen _ _

theorem direct_eq (f : (ZMod q.val)ˣ →* G) (hf : f (D.gen q) = t) :
    D.direct q t ok = f :=
  (MonoidHom.eq_iff_eq_on_generator (D.spans q) _ _).mpr ((D.direct_apply q t ok).trans hf.symm)

def factor (ok : orderOf t ∣ q.val - 1) := (D.direct q t ok).comp (North.cycl₁ q)

theorem factor_lc : IsLocallyConstant (D.factor q t ok) :=
  ((IsLocallyConstant.iff_continuous _).mpr (North.continuous_cycl₁ q)).comp (D.direct q t ok)

theorem away : Unramified {q} (D.factor q t ok) := by
  intro r hr i hi
  rw [factor,MonoidHom.comp_apply,North.cycl₁_unram (show q ≠ r from fun h => hr h.symm) hi,map_one]

theorem tame : ∃ g ∈ inertia q, D.factor q t ok (North.loc q g) = t := by
  obtain ⟨g,hg,e⟩ := North.cycl₁_onto_inertia q (D.gen q)
  exact ⟨g,hg,by rw [factor,MonoidHom.comp_apply,e,D.direct_apply]⟩

theorem inertia : (North.inertia q).map ((D.factor q t ok).comp (North.loc q)) =
    Subgroup.zpowers t := by
  apply le_antisymm
  · rintro _ ⟨g,_,rfl⟩
    obtain ⟨a,e⟩ := D.spans q (North.cycl₁ q (North.loc q g))
    change D.direct q t ok (North.cycl₁ q (North.loc q g)) ∈ _
    rw [← e,map_zpow,D.direct_apply]
    exact Subgroup.zpow_mem_zpowers _ _
  · obtain ⟨g,hg,e⟩ := D.tame q t ok
    exact Subgroup.zpowers_le_of_mem ⟨g,hg,e⟩

theorem unique (a : G) (ha : orderOf a ∣ q.val-1)
    (h : D.factor q t ok = D.factor q a ha) : t = a := by
  obtain ⟨g,_,e⟩ := North.cycl₁_onto_inertia q (D.gen q)
  have ht := DFunLike.congr_fun h (North.loc q g)
  rwa [factor,factor,MonoidHom.comp_apply,MonoidHom.comp_apply,e,D.direct_apply,D.direct_apply] at ht

variable (x z : (C)) (hx : orderOf x ∣ q.val-1) (ne : x ≠ 1) (eff : z ^ orderOf x = 1)
  (good : ¬bad E p q) (wide : width E p q = 2)

def entry (D : Orientation) (q : Nat.Primes) (x z : (C)) (hx : orderOf x ∣ q.val-1) (ne : x ≠ 1)
    (eff : z ^ orderOf x = 1) (good : ¬bad E p q) (wide : width E p q = 2) : Entry E p d where
  prime := q
  factor := D.factor q x hx
  label := z
  lc := D.factor_lc q x hx
  support := D.away q x hx
  activeAt := by
    obtain ⟨g,hg,e⟩ := D.tame q x hx
    exact ⟨good,⟨g,hg,e.symm ▸ ne⟩,wide ▸ (by decide)⟩
  wide := wide
  effective := by
    have h : inertiaImage p d (D.factor q x hx) q = Subgroup.zpowers x := D.inertia q x hx
    rw [h,Nat.card_zpowers]
    exact eff

end Orientation
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Orientation.direct_eq
#print axioms ECPoints.PowerLocal.Replacement.Orientation.unique
#print axioms ECPoints.PowerLocal.Replacement.Orientation.entry
