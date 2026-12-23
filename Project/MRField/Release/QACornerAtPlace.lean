import MRField.Release.QACornerSelected
import MRField.Release.QACornerGood

/-!
# The restriction of a geometric witness is crossed and tame

For an inertia element in the character kernel, it suffices to bound
the single difference at this element. Good inertia acts on the local
witness itself, even when that witness has infinite order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8600
namespace QACorner.Kummer
open MRField MRField.Orbit MRField.Arch MRScout MRScout.Selected
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t : ℕ} [Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {r : Nat.Primes} (i : qbar →+* Qpbar r.val)
local notation "J" => number K
local notation "w" => completion K K i
local notation "H" => localGal J i
local notation "τ" => localMap (k := K) i
local notation "α" => Change.model A φ hc
local notation "E" => SAV.Place.Completion (PlaceMap.place J i)
local notation "σ" => PlaceMap.pull J i
local notation "ψ" => φ.comp (SAV.Lift.res w)
local notation "β" => Change.model A ψ (Change.local_char w φ hc)
local notation "j" => Change.embed A p t w
variable {z : localGal (number K) i → Change.fibre A p t K}

theorem test_crossed (hz : z ∈ (rule A φ hc (point i)).test) (g u : H) :
    z (g*u) = z g + (α).act (τ g) (z u) := by
  let := scalars K K
  change ∃ y : Change.fibre A p t E, ∀ a : H, j (z a) = (β).boundary y (σ a) at hz
  obtain ⟨y,hy⟩ := hz
  apply Change.injective A p t w
  have eq : j ((α).act (τ g) (z u)) = (β).act (σ g) (j (z u)) :=
    (congrArg (fun a => j ((α).act a (z u))) (completion_res K K i g).symm).trans
      (Change.map_action A w φ hc (σ g) (z u))
  rw [map_add,eq,hy,hy,hy,map_mul]
  exact ((β).boundary_crossed y).2 _ _

theorem test_zero (ok : Good.localGood A i p)
    (hz : z ∈ (rule A φ hc (point i)).test) (g : H)
    (hg : g.val ∈ inertia r.val) (off : φ (τ g) = 1)
    {n : ℕ} (kill : (p^n) • z g = 0) : z g = 0 := by
  let := scalars K K
  change ∃ y : Change.fibre A p t E, ∀ a : H, j (z a) = (β).boundary y (σ a) at hz
  obtain ⟨y,hy⟩ := hz
  have e : (ψ) (σ g) = 1 := (congrArg φ (completion_res K K i g)).trans off
  have k : (p^n) • (β).boundary y (σ g) = 0 := by
    rw [← hy,← map_nsmul,kill,map_zero]
  apply Change.injective A p t w
  refine (hy g).trans (Eq.trans ?_ (map_zero j).symm)
  change (β).act (σ g) y - y = 0
  apply sub_eq_zero.mpr
  apply Subtype.ext
  funext a
  rw [twist_apply,e,inv_one,one_mul]
  apply ok g hg _ n
  have h := congrFun (congrArg Subtype.val k) a
  change (p^n) • ((pointAction A E).act (σ g) (y.val (((ψ) (σ g))⁻¹ * a)) - y.val a) = 0 at h
  rwa [e,inv_one,one_mul] at h

end QACorner.Kummer
#print axioms QACorner.Kummer.test_crossed
#print axioms QACorner.Kummer.test_zero
