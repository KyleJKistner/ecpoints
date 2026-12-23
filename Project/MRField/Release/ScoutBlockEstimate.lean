import MRField.Release.ScoutBlockCounts

/-!
# The one-sided estimate in the units used for the rank process

One bound works for all locally imposed additive subgroups and all
global spaces for a given stable coefficient subgroup. Local cuts
are allowed to include functions that are not crossed.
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

variable (ρ : DiscreteAction (SAV.GK F) M)
    (stable : ∀ g : SAV.GK F, ∀ x ∈ H, ρ.act g x ∈ H)

variable (good : Nat.Primes → Prop) (J : Finset Point)
  (P : AddSubgroup (SAV.GK F → M))
  (L : ∀ v : Point, AddSubgroup (region F v → M))

variable [Finite H]
    (N : Subgroup (GK (Arch.number F))) [N.Normal]

def shift (v : Point) : ℤ :=
  ((Nat.card (L v)).factorization p : ℤ) - (Nat.card H).factorization p

abbrev tests (odd : 2 < p) (W : Submodule k (GK B → Dual k H)) :=
  Witnesses (action p H ρ stable) N (exceptPlaces F good)
    (fun v : J => local_space p H v.val (L v.val)) W odd

theorem estimate (odd : 2 < p) (op : IsOpen (N : Set (GK B)))
    (cof : ∀ᶠ r in cofinite, good r) :
    ∃ c₀ : ℕ, ∀ (J : Finset Point), Set.InjOn (site B) J →
      ∀ (P : AddSubgroup (SAV.GK F → M)) (L : ∀ v : Point, AddSubgroup (region F v → M)),
      Finite P → (∀ v, Finite (L v)) →
      P ≤ ρ.cycles → (∀ z ∈ P, ∀ g, z g ∈ H) →
      (∀ v, ∀ z ∈ L v, ∀ g, z g ∈ H) →
      (∀ v, ∀ t ∈ H, (fun g : region F v => ρ.boundary t g.val) ∈ L v) →
      (∀ z ∈ P, ∀ v ∈ J, (fun g : region F v => z g.val) ∈ L v) →
      outside good J P →
      ∃ W : Submodule k (GK B → Dual k H), tests p H ρ stable good J L N odd W ∧
        (Nat.log p (Nat.card P) : ℤ) - finrank k W ≤ ∑ v ∈ J, shift p H L v + c₀ := by
  have : FiniteDimensional k H := Module.Finite.of_finite
  obtain ⟨c,rank⟩ := one_sided (action p H ρ stable) N odd op
    (continuous_action p H ρ stable) (exceptional_finite F good cof)
  refine ⟨c,?_⟩
  intro J uniq P L fp fl cross vp vl bounds imposed out
  let C := fun v : J => local_space p H v.val (L v.val)
  have fc (v : J) : FiniteDimensional k (C v) := by
    have := finite_view p H _ _ (onto_local F v.val) (vl v.val)
    exact Module.Finite.of_finite
  have fg : FiniteDimensional k (global_space p H P) := by
    have := finite_view p H _ P (MulEquiv.surjective back) vp
    exact Module.Finite.of_finite
  obtain ⟨W,w,b⟩ := rank J uniq C (global_space p H P) fc fg
    (fun _ hx v => global_to_local p H v.val P (L v.val)
      (fun z hz => imposed z hz v.val v.property) hx)
    (fun v => includes_constants p H v.val ρ stable (L v.val) (bounds v.val))
    (fun _ => gives_primal p H ρ stable P cross)
    (fun _ => quiet_global p H good J P out)
  refine ⟨W,w,?_⟩
  rw [log_space p H P vp,← Finset.sum_coe_sort]
  refine b.trans_eq (congrArg (· + (c : ℤ)) (Finset.sum_congr rfl ?_))
  intro v _
  rw [shift,size_space p H,size_local p H L v.val (vl v.val)]

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.shift
#print axioms MRScout.Residual.Transport.tests
#print axioms MRScout.Residual.Transport.estimate
