import Bridge.DetectionField

/-!
# Direct rational localization for arbitrary p-adic embeddings
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Detection
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Filter Topology Function
open scoped Classical
variable (e : ∀ q : Nat.Primes, qbar →+* Qpbar q)
variable {K : IntermediateField ℚ ℂ} [NumberField K] {t : Set Nat.Primes}
local notation "B" => (⊥ : IntermediateField ℚ ℂ)
local notation "T" => support B t
local notation "R" => GKS T
local notation "S" => support K t
local notation "π" => QuotientGroup.mk' (ramKernel S)


variable (t) in
def loc (q : Nat.Primes) : GQp q →* R := (pi t).comp (resQ (e q))

variable (t) in
lemma loc_continuous (q : Nat.Primes) : Continuous (loc e t q) :=
  (pi_continuous t).comp (continuous_resQ _)

lemma site_prime (v : FinPlace B) : finPlace B (e v.resPrime) = v := by
  obtain ⟨a,ha⟩ := exists_gq_comp (pointAt v) (e v.resPrime)
  rw [← ha]
  exact ((finPlace_eq_iff ..).mpr (samePlace_pre (pointAt v) (bottom a))).symm.trans
    (finPlace_pointAt v)

variable (t) in
def primeSites : t ≃ T where
  toFun q := ⟨finPlace B (e q.val),(support_finPlace B _).mpr q.property⟩
  invFun v := ⟨v.val.resPrime,v.property⟩
  left_inv q := Subtype.ext (Subtype.ext (resPrime_finPlace B (e q.val)))
  right_inv v := Subtype.ext (site_prime e v.val)

end ECPoints.Global.Detection
#print axioms ECPoints.Global.Detection.primeSites
