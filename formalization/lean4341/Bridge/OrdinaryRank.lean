import Bridge.OrdinaryStabilizer

/-!
# Counting the local conditions on a permutation module

For each local group use its own orbits on X. Fixed functions are
exactly functions on this orbit set. The degree-one rank follows
from the local Euler equality and coefficient duality.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8600

namespace ECPoints.Global.PermutationTest
open OAI.NumberTheory.Transcendence Arith Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {Γ S : Type} [Group Γ] (A : Sites Γ S) (X : Type) [MulAction Γ X]

abbrev Orbits (v : S) : Type :=
  let := MulAction.compHom X (A.loc v)
  MulAction.orbitRel.Quotient (A.D v) X

def count [Fintype S] := ∑ v, Nat.card (Orbits A X v)

variable (p : Nat.Primes)
local notation "k" => ZMod p
local notation "ν" => permute (scalar p Γ) X

def orbitEquiv (v : S) :
    (Orbits A X v → k) ≃ₗ[k] (Representation.invariants ((ν).comp (A.loc v))) := by
  let := MulAction.compHom X (A.loc v)
  let r := MulAction.orbitRel (A.D v) X
  let j : X → Orbits A X v := Quotient.mk r
  have h (g : A.D v) (x : X) : j ((A.loc v g)⁻¹ • x) = j x := by
    apply Quotient.sound
    exact ⟨g⁻¹,congrArg (· • x) (map_inv (A.loc v) g)⟩
  let toFixed : (Orbits A X v → k) →ₗ[k] (Representation.invariants ((ν).comp (A.loc v))) :=
    { toFun := fun f => ⟨f ∘ j,fun g => funext fun x => congrArg f (h g x)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective toFixed
  constructor
  · intro f g e
    funext t
    obtain ⟨x,rfl⟩ := Quotient.exists_rep t
    exact congrFun (congrArg Subtype.val e) x
  · intro f
    have hf (x y : X) (e : r x y) : f.val x = f.val y := by
      obtain ⟨g,rfl⟩ := e
      have h' := congrFun (f.property g⁻¹) y
      change f.val ((A.loc v g⁻¹)⁻¹ • y) = f.val y at h'
      rw [map_inv,inv_inv] at h'
      exact h'
    exact ⟨Quotient.lift f.val hf,rfl⟩

theorem orbit_rank [Finite X] (v : S) :
    finrank k (Representation.invariants ((ν).comp (A.loc v))) = Nat.card (Orbits A X v) := by
  let := MulAction.compHom X (A.loc v)
  let := Fintype.ofFinite (Orbits A X v)
  rw [← (orbitEquiv A X p v).finrank_eq,finrank_pi,Nat.card_eq_fintype_card]

variable {Γ' V : Type} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
  [AddCommGroup V] [Module (ZMod p) V] [Finite V] {ρ : Representation (ZMod p) Γ' V}

theorem second {q : ℕ} [Fact q.Prime] (b : Local.FieldBase p q Γ')
    (B : V ≃ₗ[k] Module.Dual k V)
    (s : ∀ g x y, B (ρ g x) (ρ g y) = b.T g (B x y))
    (m : MulCont (𝓝 : Γ' → Filter Γ')) (a : LC₁ (𝓝) ρ) :
    finrank k (Local.Tail.second m a) = finrank k ρ.invariants := by
  have lc := (IsLocallyConstant.iff_eventually_eq _).mpr a
  have hi := (Local.Euler.fixedEquiv b B s lc).finrank_eq.trans
    (Local.Top.top_dim b SESUpgrade.assemblyStep lc).symm
  rw [ker_eq] at hi
  exact (Local.Tail.comparison m a).finrank_eq.trans hi.symm

variable [TopologicalSpace Γ] [Fintype S] [Finite X]
  [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  (G : Diagram A (permute (scalar p Γ) X) (𝓝) (fun _ => 𝓝))
  (ℓ : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (ℓ v) (A.D v))
  {χ : Γ →* ZMod p} (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  (B : (X → ZMod p) ≃ₗ[ZMod p] Module.Dual (ZMod p) (X → ZMod p))
  (sim : ∀ g x y, B (permute (scalar p Γ) X g x)
    (permute (scalar p Γ) X g y) = χ g * B x y)

include G agree sim in
theorem rank (deg : ∑ v, (b v).deg = 1)
    (zero : ∀ v, D (b v).deg ((ν).comp (A.loc v)) = 0) :
    finrank k (LocalH1 A ν (fun _ => 𝓝)) = 2 * count A X + Nat.card X := by
  have : ∀ v, Finite (LocalH2 G v) := fun v => (site_finite G ℓ b v).2
  have : ∀ v, Module.Free k (LocalH2 G v) := fun _ => by infer_instance
  have hh (v : S) : finrank k (LocalH2 G v) = Nat.card (Orbits A X v) := by
    refine (second p (b v) B ?_ (G.local_mul v) (G.action v)).trans (orbit_rank A X p v)
    intro g x y
    rw [MonoidHom.comp_apply,sim,agree]
    rfl
  let := Fintype.ofFinite X
  rw [local_total G ℓ b agree B sim deg zero,finrank_pi_fintype,finrank_pi,Nat.card_eq_fintype_card]
  simp_rw [hh]
  rfl

end ECPoints.Global.PermutationTest

#print axioms ECPoints.Global.PermutationTest.rank
