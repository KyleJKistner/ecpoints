import Selmer.TowerAtPlace
import Selmer.BaselineControl
import Selmer.GeoPositive
import Selmer.WildTower

/-!
# Local choices on the restriction of a single tower

The geometric option builds its own integral presentation and the ordinary
option uses the reduction map and the positive residual dimension.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Boundary ContinuousFibre FibreSubgroup KummerControl KummerPreimage KummerPreimage.Tower
  KummerPreimage.Tower.Place Module

variable {Γ : Type*} {A J T : Type} [Group Γ] [AddCommGroup A] [CommRing J]
  [AddCommGroup T] [Module J T] {π : J} {M : Γ →* AddMonoid.End A}
  {L : Γ →* Module.End J T} {N : Γ → Filter Γ}
  {W : Tower π L N M} (c : W.Compatible)
  {R k V V₀ : Type*} [CommRing R] [Field k] [AddCommGroup V] [Module R V]
  [AddCommGroup V₀] [Module k V₀] {m : ℕ}
  {L' : Γ →* Module.End R V} {L₀ : Γ →* Module.End k V₀}
  (Q : Level π m L L') (Q₀ : Level π 1 L L₀)
  {D : Type} [Group D] (j : D →* Γ) (O : D → Filter D)

structure LocalPoints (W : Tower π L N M) (j : D →* Γ) (O : D → Filter D) where
  B : Type
  [group : AddCommGroup B]
  U : D →* AddMonoid.End B
  v : W.Place j U O
  finite : ∀ b, (Set.range fun g => U g b).Finite
  torsion : v.localTower.FixedFinite

attribute [instance] LocalPoints.group

variable {j O}
def LocalPoints.data (P : LocalPoints W j O) (digits : Digits π) :=
  P.v.points c digits P.finite P.torsion

def LocalPoints.division (P : LocalPoints W j O) (digits : Digits π) (hm : 0 < m) :=
  Wild.division (P.data c digits) (localLevel Q j) ((torsionSequence c Q).restrict j)
    (P.v.identify c Q) hm

variable [Nontrivial V₀]
def LocalPoints.residual (P : LocalPoints W j O) (digits : Digits π) (hm : 0 < m) :=
  Wild.residual (P.data c digits) (localLevel Q j) ((torsionSequence c Q).restrict j)
    (P.v.identify c Q) hm (localLevel Q₀ j)

variable [Finite V] [Finite V₀] (j O)
set_option maxHeartbeats 1500000 in
inductive AtTower (digits : Digits π) (hm : 0 < m) (mul : MulCont O) :
    Positive (L'.comp j) O → Submodule J (H1 ((primaryAction c).comp j) O) → Prop
  | silent (fixed : ∀ w, (∀ g, L₀ (j g) w = w) → w = 0) :
      AtTower digits hm mul (Positive.silent _ _) ⊥
  | geometric (P : LocalPoints W j O) [finite : Finite (P.v.localTower.quotient 1)]
      (complete : Complete π) (uniformizer : Uniformizer π) :
      AtTower digits hm mul (((P.data c digits).decomposition complete uniformizer).positive
        (localLevel Q j)) (P.data c digits).infinite
  | ordinary (P : LocalPoints W j O) {B : Type} [AddCommGroup B]
      {H : Subgroup D} [H.Normal] {U : Submodule J (primaryGroup c)}
      (C : Wild.Reduction (P.division c Q digits hm) H B U)
      (comp : Wild.Compact O) {p : ℕ} (hp : Irreducible p) (lat : Wild.LatticeAt p (rational P.U))
      (cyc : (P.v.localTower.φ + 1) ^ p = 1)
      (dim : finrank k (PositiveH1 (C.positive (P.residual c Q Q₀ digits hm) Q₀.surj mul)) = 1) :
      AtTower digits hm mul (C.positive ((torsionSequence c Q).restrict j) Q.surj mul)
        (P.data c digits).infinite

variable {c Q Q₀ j O}
set_option maxHeartbeats 1800000 in
theorem AtTower.rule {digits : Digits π} {hm : 0 < m} {mul : MulCont O}
    {F : Positive (L'.comp j) O} {P : Submodule J (H1 ((primaryAction c).comp j) O)}
    (h : AtTower c Q Q₀ j O digits hm mul F P) :
    Rule ((torsionSequence c Q).restrict j) F P := by
  cases h with
  | silent fixed =>
    have X := (torsionSequence c Q₀).restrict j
    refine Or.inl (Or.inr ⟨rfl,rfl,fixed_of_residue (L₀ := L₀.comp j) fixed
      (primary c) X.i X.injective X.equivariant ?_⟩)
    intro y hy
    exact (X.exactness y).mp (by rw [pow_one,hy])
  | geometric P complete uniformizer =>
    exact Or.inl (((P.data c digits).decomposition complete uniformizer).certified
      (localLevel Q j) ((torsionSequence c Q).restrict j) (P.v.identify c Q))
  | ordinary P C comp hp lat cyc dim =>
    exact Or.inr (Wild.tower_ordinary (P.data c digits) (localLevel Q j)
      ((torsionSequence c Q).restrict j) (P.v.identify c Q) hm
      (localLevel Q₀ j) C Q.surj mul comp hp lat cyc dim)

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.AtTower.rule
