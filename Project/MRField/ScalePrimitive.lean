import MRField.ScaleCarrier
import MRField.Release.QAInterpActiveGrid

/-! # The cost of arbitrary boundary corrections after scaling the point classes -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8600
namespace MRField.ChangeLattice
open Orbit SAV QAInterp MRChecks.Power MRChecks.Interpolation Finset
attribute [local instance 5000] pieceAdd pieceModule
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m l M n d b : ℕ}
    [hp : Fact p.Prime] (P : QADuality.Piece A p t) (F : Grid k p m t l M)
    (u v : Fin l → Fin M) (side : Bool) (j : Fin l) (J : Finset (Fin l)) (c₀ : P.lattice)
    {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p t)
    (I : Set (GK k)) (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "X" => P.values side F u v
local notation "X₀" => (fun S => π^b • X S)

theorem scaled_adjustment {φ : GK k →* Indices p t} {hc : IsLocallyConstant φ}
    {x : GK k → P.lattice} (ne : ¬ P.KilledAt φ hc x 1) (b : ℕ) :
    ∃ g, π • (π^b • x g) - scalar p t (φ g)⁻¹ • P.representation g c₀ + c₀ ∉
      multiples π (b+2) P.lattice := by
  by_contra! all
  apply ne
  refine ⟨⟨QADuality.Trace.digitAt A c₀.val (b+2),
    (P.range_iff c₀.val).mp c₀.prop (b+2)⟩,fun g => ?_⟩
  have hz := (value_zero _ (b+2)).mpr ((P.multiples_iff _ (b+2)).mpr (all g))
  change π • (π^b • (x g).val).val (b+2) - scalar p t (φ g)⁻¹ •
    untwisted (pointAction A k) p t g (c₀.val.val (b+2)) + c₀.val.val (b+2) = 0 at hz
  have h : (π^b • (x g).val).val (b+1) = (x g).val.val 1 := by
    rw [Nat.add_comm b 1]
    exact shift_at (x g).val 1 b
  rw [(π^b • (x g).val).prop.2 (b+1),h,scalar_smul] at hz
  change (x g).val.val 1 =
    shift (LastStep p t) (Geom A) (φ g)⁻¹
      (untwisted (pointAction A k) p t g (c₀.val.val (b+2))) - c₀.val.val (b+2)
  exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact hz)

variable {F u v side j J c₀}
    (active : ∀ S ⊂ insert j J, P.Active m side (F.χ (vertex u v S)))
    (T : Cut F u v side P.representation (fun S => (Coeff.pi p t)^b • P.values side F u v S) c₀ j J)
include active

theorem scaled_on_trace : T.OnTrace P.lattice.subtype := by
  refine ⟨Subtype.val_injective,fun _ _ => rfl,fun y q => (P.multiples_iff y q).mp,?_⟩
  intro S hs
  obtain ⟨o,hx,_,_⟩ := P.valid side _ (active S hs)
  exact (conditions A (fun _ : Unit => Set.univ) (fun _ => atVertex F u v side S)).smul_mem
    (π^b) (hx.local_mem (fun _ : Unit => Set.univ) (fun _ => atVertex F u v side S)
      (fun _ _ _ => rfl))

theorem scaled_primitive : ∃ g, T.raw g ∅ ∉ multiples π (b+2) P.lattice := by
  have sub : (∅ : Finset (Fin l)) ⊂ D :=
    Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,(insert_ne_empty _ _).symm⟩
  obtain ⟨_,_,ne,_⟩ := P.valid side _ (active ∅ sub)
  obtain ⟨g,hg⟩ := scaled_adjustment P c₀ ne b
  refine ⟨g,?_⟩
  have he := T.read g ∅ sub
  simp only [eval,powerset_empty,sum_singleton,card_empty,pow_zero,one_smul] at he
  rw [he]
  exact hg

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.scaled_adjustment
#print axioms MRField.ChangeLattice.scaled_on_trace
#print axioms MRField.ChangeLattice.scaled_primitive
