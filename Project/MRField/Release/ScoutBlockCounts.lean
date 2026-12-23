import MRField.Release.ScoutBlockSites

/-!
# Uniform exceptional support and the host score

Only a fixed set of rational primes is excluded. The global logarithm
and the local exponents in the sampling process coincide with the
dimensions of the two displayed spaces.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual.Transport
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField Function Filter Topology Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    {M : Type} [AddCommGroup M] (H : AddSubgroup M) [Module (ZMod p) H]
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)
local notation "id₀" => MonoidHom.id (GK B)

variable (good : Nat.Primes → Prop) (J : Finset Point)
  (P : AddSubgroup (SAV.GK F → M))
  (L : ∀ v : Point, AddSubgroup (region F v → M))

variable (F) in
abbrev exceptPlaces :=
  ECPoints.Global.Detection.support B {r | ¬ good r}

variable (F) in
theorem exceptional_finite (cof : ∀ᶠ r in cofinite, good r) :
    (exceptPlaces F good).Finite :=
  ECPoints.Global.Detection.support_finite B cof

variable (F) in
abbrev quiet (v : Point) :=
  (inertiaAt B v.2).map (MulEquiv.toMonoidHom back)

def outside : Prop :=
  ∀ z ∈ P, ∀ v : Point, good v.1 → (∀ w ∈ J, site B v ≠ site B w) →
    ∀ g ∈ quiet F v, z g = 0

theorem quiet_global (out : outside good J P)
    {x : GK B → H} (hx : x ∈ global_space p H P) :
    quiet_outside (exceptPlaces F good) J x := by
  obtain ⟨z,hz,eq⟩ := hx
  intro v hv hm g hg
  let i : Point := ⟨v.resPrime,pointAt v⟩
  have hi : good i.1 := of_not_not hv
  have hn (w : Point) (hw : w ∈ J) (he : site B i = site B w) : False :=
    hm ⟨w,hw,he.symm.trans (finPlace_pointAt v)⟩
  exact Subtype.ext ((eq g).trans (out z hz i hi hn (back g) ⟨g,hg,rfl⟩))

theorem log_space [Finite P] (values : ∀ z ∈ P, ∀ g, z g ∈ H) :
    Nat.log p (Nat.card P) = finrank k (global_space p H P) := by
  rw [view_card p H back P (MulEquiv.surjective back) values,
    Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem size_space [Finite H] : (Nat.card H).factorization p = finrank k H := by
  rw [std_card p H]
  simp [(Fact.out : p.Prime).factorization_pow]

theorem size_local (v : Point) [Finite (L v)]
    (values : ∀ z ∈ L v, ∀ g, z g ∈ H) :
    (Nat.card (L v)).factorization p = finrank k (local_space p H v (L v)) := by
  rw [view_card p H _ _ (onto_local F v) values]
  simp [(Fact.out : p.Prime).factorization_pow,local_space]

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.exceptPlaces
#print axioms MRScout.Residual.Transport.exceptional_finite
#print axioms MRScout.Residual.Transport.quiet
#print axioms MRScout.Residual.Transport.outside
#print axioms MRScout.Residual.Transport.quiet_global
#print axioms MRScout.Residual.Transport.log_space
#print axioms MRScout.Residual.Transport.size_space
#print axioms MRScout.Residual.Transport.size_local
