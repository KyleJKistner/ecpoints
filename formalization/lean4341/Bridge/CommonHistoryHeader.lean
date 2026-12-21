import Bridge.CommonHistoryBase

/-!
# A finite observation chosen using a common old source and old directions
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
open ECPoints.Local.Points FibreSubgroup AllPlaces
open scoped Classical ECPoints.Tate


open ECPoints.Global.Prime ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame Frobenius

namespace CommonHistory
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {s : Set Nat.Primes} {α : ∀ q, Submodule (ZMod p) (classesAt E p q)}
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  {ψ : North.GQ →* R} {T : Type}


namespace Source
variable (S : Source E p s α ψ)

abbrev residual := action E p S.allowed

structure Directions (S : Source E p s α ψ) (T : Type) where
  δ : T → Additive (GKS (supQ s)) →+ Fin p.val
  lc : ∀ i, LC₁ (𝓝) (fun g => δ i (.ofMul g))
  acts : ∀ g h, History.coordinates S.residual δ g = History.coordinates S.residual δ h →
    S.β g = S.β h

variable (L : S.Directions T)

abbrev header := History.coordinates S.residual L.δ

theorem header_lc [Finite T] : LC₁ (𝓝) (S.header L) :=
  History.head_lc _ _ S.F.act L.lc

theorem header_char (g h : GKS (supQ s)) (e : S.header L g = S.header L h) :
    character S.hp g = character S.hp h := by
  have d := action_det E p S.allowed S.hp
  exact (d g).symm.trans ((congrArg LinearMap.det
    (History.head_action S.residual L.δ e)).trans (d h))

theorem header_scale (g h : GKS (supQ s)) (e : S.header L g = S.header L h) :
    Prefix.line S.hp R g = Prefix.line S.hp R h :=
  congrArg (algebraMap (ZMod p) R) (S.header_char L g h e)

theorem scalar (g : GKS (supQ s)) :
    Prefix.line S.hp R g = algebraMap (ZMod p) R (character S.hp g) := rfl

variable (odd : 2 < p.val) [FiniteDimensional (ZMod p) R]
  {d : ℕ} (x : S.Columns d) (U : Finset s)

abbrev recording :=
  History.oldRecord S.marks S.hp odd S.chart S.scalar S.data x U
    (S.header L) L.acts (S.header_scale L)

local notation "m" => recording S L odd x U


theorem capture (g h : GKS (supQ s)) (he : (m).π g = (m).π h) :
    S.residual g = S.residual h ∧ ∀ i, L.δ i (.ofMul g) = L.δ i (.ofMul h) := by
  have eq : History.coordinates S.residual L.δ g = History.coordinates S.residual L.δ h :=
    congrArg (m).projected he
  exact ⟨History.head_action _ _ eq,History.head_characters _ _ eq⟩

variable [Finite T] [Finite R]

omit [Finite R] in
theorem recorded_lc : LC₁ (𝓝) (m).π :=
  History.old_lc S.marks S.hp odd S.chart S.scalar S.data x U
    (S.header L) L.acts (S.header_scale L) (S.header_lc L)

theorem recorded_finite : Finite (m).Q :=
  History.old_finite S.marks S.hp odd S.chart S.scalar S.data x U
    (S.header L) L.acts (S.header_scale L)

theorem recorded_degree :
    Nat.card (m).Q ≤ Nat.card (History.LinearGroup p) * p.val ^ Nat.card T *
      Nat.card R ^ (2 * d + d ^ 2) := by
  have h := History.degree_formula p T (Fin d) R
    (History.old_bound S.marks S.hp odd S.chart S.scalar S.data x U
      (S.header L) L.acts (S.header_scale L))
  rw [Nat.card_fin] at h
  exact h

end Source
end CommonHistory
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.capture
#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.recorded_degree
