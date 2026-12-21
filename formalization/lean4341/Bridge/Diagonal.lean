import Bridge.CohomologySplit

/-!
# The coset power and its diagonal summand

Construct both coefficient pairings and the two adjunctions on the
nose. Trivial local positive complexes on the auxiliary diagram are
only placeholders for the archived ordinary and compact cochain APIs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace ECPoints.Global.Diagonal
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open Function Module Representation
open scoped Topology

variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
  {μ : Representation k Γ V} (X : Type) [Fintype X] [MulAction Γ X]
  (B : V ≃ₗ[k] Module.Dual k V)

def pairing : (X → V) →ₗ[k] Module.Dual k (X → V) where
  toFun y :=
    { toFun := fun z => ∑ x, B (y x) (z x)
      map_add' := fun u v => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
      map_smul' := fun r u => by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply] }
  map_add' y z := LinearMap.ext fun u => by
    change ∑ x, B ((y+z) x) (u x) = (∑ x, B (y x) (u x)) + (∑ x, B (z x) (u x))
    simp only [Pi.add_apply,map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' r z := LinearMap.ext fun u => by
    change ∑ x, B ((r • z) x) (u x) = r • (∑ x, B (z x) (u x))
    simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply,Finset.smul_sum]

omit [MulAction Γ X] in
theorem pairing_injective : Injective (pairing X B) := by
  classical
  have single (y : X → V) (x : X) (v : V) : pairing X B y (Pi.single x v) = B (y x) v := by
    change ∑ a, B (y a) ((Pi.single x v : X → V) a) = _
    rw [Finset.sum_eq_single x,Pi.single_eq_same]
    · intro a _ ne
      rw [Pi.single_eq_of_ne ne,map_zero]
    · simp
  intro y z e
  funext x
  apply B.injective
  exact LinearMap.ext fun v => by rw [← single,← single,e]

def perfect [Finite V] : (X → V) ≃ₗ[k] Module.Dual k (X → V) :=
  LinearEquiv.ofBijective (pairing X B)
    ⟨pairing_injective X B,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (dualEquiv k (X → V)).finrank_eq).mp (pairing_injective X B)⟩

variable [StarRing k] [TrivialStar k] (f : Translation.Form k V)
  (pair : ∀ x y, B x y = f.pair x y) {χ : Γ →* k}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)

def form : Translation.Form k (X → V) where
  pair x y := ∑ t, f.pair (x t) (y t)
  add x y z := by simp only [Pi.add_apply,f.add,Finset.sum_add_distrib]
  smul a x y := by simp only [Pi.smul_apply,f.smul,Finset.mul_sum]
  skew x y := by
    simp only [star_trivial,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [f.skew,star_trivial]

omit [MulAction Γ X] in
include pair in
theorem agrees [Finite V] (x y : X → V) : perfect X B x y = (form X f).pair x y :=
  Finset.sum_congr rfl fun t _ => pair (x t) (y t)

include s in
theorem scale (g : Γ) (x y : X → V) :
    (form X f).pair (permute μ X g x) (permute μ X g y) = χ g * (form X f).pair x y := by
  change ∑ t, f.pair (μ g (x (g⁻¹ • t))) (μ g (y (g⁻¹ • t))) =
    χ g * (∑ t, f.pair (x t) (y t))
  simp_rw [s]
  rw [← Finset.mul_sum]
  exact congrArg (χ g * ·) (Equiv.sum_comp (MulAction.toPerm (g⁻¹))
    (fun t => f.pair (x t) (y t)))

def retract (unit : (Fintype.card X : k) ≠ 0) : Retract μ (permute μ X) f (form X f) where
  i := diag μ X
  r := (Fintype.card X : k)⁻¹ • aug μ X
  a := aug μ X
  j := (Fintype.card X : k)⁻¹ • diag μ X
  ri x := by
    change (Fintype.card X : k)⁻¹ • (∑ _ : X, x) = x
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ unit]
  aj x := by
    change ∑ _ : X, (Fintype.card X : k)⁻¹ • x = x
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,smul_inv_smul₀ unit]
  ia x y := by
    change (∑ t, f.pair x (y t)) = f.pair x (∑ t, y t)
    simp only [← pair,map_sum]
  rj x y := by
    change f.pair ((Fintype.card X : k)⁻¹ • ∑ t, x t) y =
      ∑ t, f.pair (x t) ((Fintype.card X : k)⁻¹ • y)
    simp only [f.smul,f.smul_right,star_trivial,← pair,map_sum,LinearMap.sum_apply,Finset.mul_sum]



end ECPoints.Global.Diagonal
#print axioms ECPoints.Global.Diagonal.retract
#print axioms ECPoints.Global.Diagonal.perfect
