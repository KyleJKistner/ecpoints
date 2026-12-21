import Bridge.CommonHistoryCombined

/-!
# Exact uniformity of corrected values on every silent abelian fibre
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


section Abstract
variable {F M : Type*} [Group F] [AddCommGroup M] [Finite F]
    (T : F → Prop) (read : F → M) (Z : Set M)
    (shift : ∀ y ∈ Z, ∀ z ∈ Z,
      ∃ u : F, ∀ x, T x → T (u*x) ∧ read (u*x) = read x + (z-y))

include shift in
theorem shift_le {y z : M} (hy : y ∈ Z) (hz : z ∈ Z) :
    Nat.card {x // T x ∧ read x = y} ≤ Nat.card {x // T x ∧ read x = z} := by
  obtain ⟨u,h⟩ := shift y hy z hz
  exact Nat.card_le_card_of_injective
    (fun x => ⟨u*x.val, (h x.val x.property.1).1,
      (h x.val x.property.1).2.trans (by rw [x.property.2]; abel)⟩)
    (fun _ _ he => Subtype.ext (mul_left_cancel (congrArg Subtype.val he)))

include shift in
theorem shift_count [Finite Z] (inside : ∀ x, T x → read x ∈ Z) {z : M} (hz : z ∈ Z) :
    Nat.card {x // T x} = Nat.card Z * Nat.card {x // T x ∧ read x = z} := by
  let _ := Fintype.ofFinite Z
  let r : {x // T x} → Z := fun x => ⟨read x.val,inside _ x.property⟩
  have he := (Nat.card_congr (Equiv.sigmaFiberEquiv r)).symm
  rw [Nat.card_sigma] at he
  rw [he]
  calc
    _ = ∑ _y : Z, Nat.card {x // T x ∧ read x = z} := by
      apply Finset.sum_congr rfl
      intro y _
      have eq : Nat.card {x // r x = y} = Nat.card {x // T x ∧ read x = y.val} :=
        Nat.card_congr ⟨fun x => ⟨x.val.val,x.val.property,congrArg Subtype.val x.property⟩,
          fun x => ⟨⟨x.val,x.property.1⟩,Subtype.ext x.property.2⟩,fun _ => rfl,fun _ => rfl⟩
      rw [eq]
      exact Nat.le_antisymm (shift_le T read Z shift y.property hz) (shift_le T read Z shift hz y.property)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]

end Abstract

namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

open ECPoints.Curve.Record
variable {n : ℕ}
local notation "M₀" => level p n
local notation "C₀" => BaseGal p n
local notation "K₀" => extraKernel E q r η (level p n)

abbrev Herm (p : Nat.Primes) (r : Fin j × Fin l → ℕ) (q : Fin j × Fin l) (d : ℕ) :=
  {Z : Matrix (Fin d) (Fin d) (OldRing p r q) | Zᴴ = Z}

theorem uniform_count (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {F A : Type*} [Group F] [Finite F] [CommGroup A]
    (ψ : C₀ →* A) (f : C₀ →* F) (onto : Function.Surjective f)
    (T₀ : F → Prop) (read : F → Matrix (Fin d) (Fin d) R)
    (silent : ∀ g, T₀ (f g) → Curve.Silent E p g.val)
    (preserve : ∀ g h : C₀, Curve.residual E p h.val = Curve.residual E p g.val →
      ψ h = ψ g → T₀ (f g) → T₀ (f h))
    (recorded : ∀ g, T₀ (f g) → read (f g) = a.absolute.value g.val)
    {Z : Matrix (Fin d) (Fin d) R} (hz : Zᴴ = Z) :
    Nat.card {x // T₀ x} = Nat.card (Herm p r q d) * Nat.card {x // T₀ x ∧ read x = Z} := by
  refine shift_count T₀ read (Herm p r q d) ?_ ?_ hz
  · intro Y hy Z hz
    obtain ⟨w,_,ht⟩ := a.translate (M₀) hi wit (Z-Y)
      (by rw [conjTranspose_sub,show Zᴴ = Z from hz,show Yᴴ = Y from hy])
    let u : K₀ →* C₀ := Subgroup.inclusion extra_base
    let t := u (Translation.word w)
    have hr : Curve.residual E p t.val = 1 := word_action (M₀) w
    have he : ψ t = 1 := Translation.Cochain.word_abelian (ψ.comp u) w
    refine ⟨f t,fun x => ?_⟩
    obtain ⟨g,rfl⟩ := onto x
    intro hg
    rw [← map_mul]
    have hw := preserve g (t*g) (by rw [Subgroup.coe_mul,map_mul,hr,one_mul])
      (by rw [map_mul,he,one_mul]) hg
    refine ⟨hw,?_⟩
    rw [recorded _ hw,recorded _ hg]
    exact (ht _ (a.silent_base (silent g hg))).2.2.2
  · intro x
    obtain ⟨g,rfl⟩ := onto x
    intro hg
    rw [recorded _ hg]
    exact a.absolute.value_hermitian a.absolute_symmetric (a.silent_base (silent g hg))

#print axioms uniform_count

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
