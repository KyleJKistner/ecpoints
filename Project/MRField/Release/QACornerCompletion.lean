import MRField.Release.QACornerDescent
import MRField.Release.ScoutAcross

/-!
# Use the single completion compatible with the chosen embedding

The local finite tests concern the pullback along this one lift. The
extension of a local cochain away from the decomposition group is free.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500
namespace QACorner
open MRField.Arch MRScout MRScout.Selected MRScout.UnitLocal MRScout.MulBar
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CentralLift
variable (k K : Type) [Field k] [Field K] [NumberField K] [Algebra k K]
    {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
local notation "J" => number K
local notation "G" => SAV.GK K
local notation "U" => (AlgebraicClosure K)ˣ
local notation "H" => localGal J e
local notation "v" => PlaceMap.place J e
local notation "E" => SAV.Place.Completion v
local notation "τ" => PlaceMap.pull J e

abbrev completion :=
  letI := scalars k K
  ((v).lift k).comp (compatible k K e).choose

theorem completion_res (g : H) :
    letI := scalars k K
    (completion k K e).res (τ g) = localMap (k := K) e g := by
  let := scalars k K
  exact (compatible k K e).choose_spec.2 g

theorem completion_test (z : G → G → U)
    (h : letI := scalars k K; Across.test (completion k K e) z) :
    trivialAt e (Across.archive z) := by
  let := scalars k K
  let a := completion k K e
  obtain ⟨b,lb,hb⟩ := h
  let u := Units.map (PlaceMap.top J e).toMonoidHom
  have mv (g : H) (x : (AlgebraicClosure E)ˣ) :
      (UnitLocal.base J e).act g (u x) = u (spin (τ g) x) :=
    Units.ext ((PlaceMap.pull_spec J e g x.val).symm)
  have send_top (x : U) : u (Units.map a.top.toRingHom.toMonoidHom x) = emb e (Across.send K x) :=
    Units.ext ((compatible k K e).choose_spec.1 x.val)
  refine ⟨fun g => u (b (τ g)),(lb.comp_continuous (PlaceMap.continuous J e)).comp u,?_⟩
  intro g i
  rw [d,mv,map_mul,div_mul_eq_mul_div,mul_comm,← map_mul,← map_div,hb,send_top,
    completion_res,completion_res]
  rfl

omit [Field k] [Algebra k K] in
theorem injective_localMap : Function.Injective (localMap (k := K) e) :=
  (group K).symm.injective.comp (resK_injective J e)

end QACorner
#print axioms QACorner.completion_res
#print axioms QACorner.completion_test
#print axioms QACorner.injective_localMap
