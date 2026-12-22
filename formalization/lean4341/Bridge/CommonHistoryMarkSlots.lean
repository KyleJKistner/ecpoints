import Bridge.CommonHistoryMarkReading
import Bridge.CommonHistoryEstimate
import Bridge.NorthQuiet

/-!
# Actual compatible marks in one trial interval
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.Marking
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic hiding Frob


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

open ECPoints.PowerLocal ECPoints.Conductor
open ECPoints.Global.NorthBridge (Frob)
open ECPoints.Global.NorthBridge
open FrobeniusAverage

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {p : Nat.Primes} {k n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

local notation "N" => p.val ^ (n+1)
local notation "M" => p.val ^ (k+1)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (B base : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (x y : ℝ)

def slot (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (C : Subgroup G) (B : Finset Nat.Primes)
    (z : B → Multiplicative (ZMod (p.val ^ (k+1)))) (base : Finset Nat.Primes)
    (x y : ℝ) : Finset (Nat.Primes × G) :=
  (window x y base ×ˢ univ).filter fun t =>
    Subgroup.zpowers t.2 = C ∧ orderOf t.2 ∣ t.1.val-1 ∧
    MarkedData.width E p t.1 = 0 ∧ tameReading p k ℓ B t = z

theorem mem_slot (i : Nat.Primes) (g : G) :
    (i,g) ∈ slot E p k ℓ C B z base x y ↔ i ∈ window x y base ∧
    Subgroup.zpowers g = C ∧ orderOf g ∣ i.val-1 ∧
    MarkedData.width E p i = 0 ∧ tameReading p k ℓ B (i,g) = z := by
  simp only [slot,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true]

def insertMark (T : InertiaType ℓ C n k) (hk : k ≤ n)
    (t : Nat.Primes × (ZMod (p.val ^ (n+1)))ˣ) : Nat.Primes × G :=
  (t.1,(chart T hk t.1 t.2).val)

theorem insert_inj : Function.Injective (insertMark T hk) := by
  rintro ⟨q,u⟩ ⟨r,v⟩ h
  obtain rfl : q = r := congrArg Prod.fst h
  exact Prod.ext rfl ((chart T hk q).injective (Subtype.ext (congrArg Prod.snd h)))

theorem exists_insert {t : Nat.Primes × G} (h : Subgroup.zpowers t.2 = C) :
    ∃ u, insertMark T hk (t.1,u) = t := by
  obtain ⟨u,hu⟩ := (chart T hk t.1).surjective ⟨t.2,h⟩
  exact ⟨u,Prod.ext rfl (congrArg Subtype.val hu)⟩


theorem silent_iff (q : Nat.Primes) (τ : North.GQ) :
    Curve.Silent E p (τ⁻¹*Frob q*τ) ↔ MarkedData.width E p q = 0 := by
  have h : Curve.Silent E p (Frob q) ↔ MarkedData.width E p q = 0 := by
    rw [MarkedData.width,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot',residual_silent_iff]
    simp only [LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
    rfl
  rw [← h,residual_silent_iff,residual_silent_iff]
  constructor
  · exact fixed_of_conj E p (Frob q) τ
  · intro h
    apply fixed_of_conj E p _ τ⁻¹
    rwa [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      mul_assoc,mul_inv_cancel,mul_one]

theorem splits_iff (ne : q ≠ p) (τ : GQ) :
    τ⁻¹ * Frob q * τ ∈ BaseGal p n ↔ (N) ∣ q.val-1 := by
  rw [BaseGal,cut_fixing _ (level_lc p n),MonoidHom.mem_ker,
    map_mul,map_mul,map_inv,mul_comm (level p n τ)⁻¹,mul_assoc,inv_mul_cancel,mul_one]
  exact level_frob p n ne

def freeze (z : B → Multiplicative (ZMod (p.val ^ (k+1)))) : Kummer.Labels B (M) :=
  fun i => Kummer.encode (M) (z i)

#print axioms silent_iff
#print axioms insert_inj

end ECPoints.Conductor.HaarFinite.Marking
