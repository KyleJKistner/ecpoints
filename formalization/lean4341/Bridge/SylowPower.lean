import Bridge.Diagonal
import Bridge.LocalPermutation

/-!
# The Sylow permutation construction for global duality

The finite quotient only needs to record the coefficient and scalar
characters. Every local action on its cosets may have multiple orbits.
Each local stabilizer has p-power image in that quotient. The numerical
Euler conditions for this auxiliary module are therefore consequences,
and the compact-injection hypothesis is on its raw compact adjoint.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

namespace ECPoints.Global.SylowPower
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
  ScalarRealization ScalarRealization.Compact Subcomplex ArithDual
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {Γ Q V S : Type} [Group Γ] [Group Q] [Finite Q]
  [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) Γ V} {χ : Γ →* ZMod p}
  (φ : Γ →* Q) (P : Sylow p Q)
local notation "k" => ZMod p
local notation "X" => Q ⧸ (P : Subgroup Q)

/-- Tensor the original module with the indicated coset permutation. -/
abbrev power (μ : Representation k Γ V) : Representation k Γ (X → V) :=
  let := MulAction.compHom X φ
  permute μ X

omit [Finite Q] in
theorem fix_power (g : Q) (x : X) (hx : g • x = x) :
    ∃ n : ℕ, g ^ p.val ^ n = 1 := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  change ((g*y : Q) : X) = y at hx
  have h : MulAut.conj y⁻¹ g ∈ (P : Subgroup Q) := by
    change y⁻¹*g*(y⁻¹)⁻¹ ∈ (P : Subgroup Q)
    rw [inv_inv,mul_assoc]
    exact QuotientGroup.eq.mp hx.symm
  obtain ⟨n,hn⟩ := P.isPGroup' ⟨_,h⟩
  exact ⟨n,(MulAut.conj y⁻¹).injective (by
    rw [map_pow,map_one]
    exact congrArg Subtype.val hn)⟩

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] {A : Sites Γ S}
  [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (lc : IsLocallyConstant φ)
  (q : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (q v) (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)

/-- Auxiliary ordinary and compact cochains only. The positive
complexes here are placeholders and never enter the adjoint. -/
def auxiliary : Diagram A (power φ P μ) (𝓝) (fun _ => 𝓝) where
  mul := G.mul
  local_mul := G.local_mul
  loc := G.loc
  act := by
    let := MulAction.compHom X φ
    exact (IsLocallyConstant.iff_eventually_eq _).mp
      (LocalPermutation.lc_power ((IsLocallyConstant.iff_eventually_eq _).mpr G.act)
        (fun x : X => lc.comp (fun g : Q => g • x)))
  pos := fun _ => Positive.silent _ _

omit [IsTopologicalGroup Γ] in
include G lc agree in
theorem local_zero [Finite V] (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker) (v : S) :
    D (b v).deg ((power φ P μ).comp (A.loc v)) = 0 := by
  let ψ := φ.comp (A.loc v)
  let := MulAction.compHom X ψ
  have hp : IsLocallyConstant ψ := lc.comp_continuous (continuous_iff_continuousAt.mpr (G.loc v))
  have e : (power φ P μ).comp (A.loc v) = permute (μ.comp (A.loc v)) X := by
    ext g f x
    change μ (A.loc v g) (f (φ (A.loc v g)⁻¹ • x)) =
      μ (A.loc v g) (f (φ (A.loc v g⁻¹) • x))
    rw [map_inv (A.loc v) g]
  rw [e]
  apply LocalPermutation.defect_zero (b v)
    ((IsLocallyConstant.iff_eventually_eq _).mpr (G.action v))
    (fun x : X => hp.comp fun g : Q => g • x)
  intro x g hg
  obtain ⟨n,hn⟩ := fix_power P (ψ g) x hg
  have hk : A.loc v (g ^ p.val ^ n) ∈ φ.ker := by
    rw [MonoidHom.mem_ker,map_pow,map_pow]
    exact hn
  refine ⟨Units.ext ?_,n,hm hk⟩
  have hc : χ (A.loc v (g ^ p.val ^ n)) = 1 := hχ hk
  rw [map_pow,map_pow,agree] at hc
  have h := FiniteField.pow_card_pow n ((b v).w g).val
  rw [ZMod.card] at h
  exact h.symm.trans hc

variable [Fintype (Q ⧸ (P : Subgroup Q))] [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {f : Translation.Form (ZMod p) V}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Finite Q] in
include s in
theorem scale (g : Γ) (x y : X → V) :
    (Diagonal.form X f).pair (power φ P μ g x) (power φ P μ g y) =
      χ g * (Diagonal.form X f).pair x y := by
  let := MulAction.compHom X φ
  exact Diagonal.scale X f s g x y

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem unit : (Fintype.card X : k) ≠ 0 := by
  rw [Ne,Fintype.card_eq_nat_card,ZMod.natCast_eq_zero_iff]
  exact P.not_dvd_index


variable [CompactSpace Γ] [Finite V] [Fintype S] [Nonempty S]
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)

/-- This is the only remaining nonscalar global duality input. -/
abbrev InjectivePower : Prop :=
  Injective (compactCup (auxiliary φ P G lc) (scale φ P s))

include agree pair in
theorem cohomology {w : Γ →* (ZMod p)ˣ} (counts : ScalarCounts p w)
    (sur : Surjective φ) (hw : φ.ker ≤ w.ker)
    (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker)
    (deg : ∑ v, (b v).deg = 1)
    (recip : ∀ a : H.H2, ∑ v,
      I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)
    (ex : ScalarRealization.Compact.Exact H K G.loc I)
    (hi : ∀ v, Injective (I v))
    (pt : InjectivePower φ P G lc s)
    (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
    (dims : ∀ v, finrank k (HAt A μ (fun _ => 𝓝) v) ≤ 2 * finrank k (positiveAt G v)) :
    Cohomology G s H K I := by
  let := MulAction.compHom X φ
  exact cohomology_of_retract G (auxiliary φ P G lc) q b agree s (scale φ P s)
    B pair (Diagonal.perfect X B) (Diagonal.agrees X B f pair) H K I recip counts ex hi deg
    (local_zero φ P G lc q b agree hm hχ) pt (counts.permute_balance lc sur hw P hm)
    (Diagonal.retract X B f pair (unit P)) silent dims

end ECPoints.Global.SylowPower
#print axioms ECPoints.Global.SylowPower.cohomology
