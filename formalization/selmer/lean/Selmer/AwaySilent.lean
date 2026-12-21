import Selmer.AwayUniform
import Selmer.GoodPlaceLocal
import Selmer.BaselineFamily

/-!
# Identifying the silent condition at a changed place

Use the original local point group, twisting it by powers of 1 + φ.
The finite and infinite conditions of the switch diagram then agree
with principality in these actual geometric points.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Primitive Bar Boundary ContinuousFibre FibreSubgroup KummerControl KummerPreimage KummerPreimage.Tower
variable {R k Γ S W I ι : Type*} [CommRing R] [Field k] [Group Γ] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p : ℕ} [NeZero p] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p}
  {Q : FixedDiagram A N O a ν} {L₀ : Γ →* Module.End k W}
  {J U E : Type} [CommRing J] [AddCommGroup U] [Module J U] [AddCommGroup E]
  {u π : J} {m : ℕ} {Jact : Γ →* Module.End J U} {geom : Γ →* AddMonoid.End E}
  {Z : Tower π Jact N geom} (c : Z.Compatible)
  (B : Level π m Jact (specialized a ν 1)) (B₀ : Level π 1 Jact L₀)
  (root : u ^ p = 1) (diff : u - 1 = π) (e : ι → Fin p)

namespace LocalPoints
variable {D : Type} [Group D] {j : D →* Γ} {V : D → Filter D}
  (P : LocalPoints Z j V) (cyc : (P.v.φ + 1)^p=1)

def switched : D →* AddMonoid.End P.B := Away.twist cyc e (ν.comp j) P.U P.v.commute

theorem embed_scalar (x : primaryGroup c) :
    (P.v.embedding c).i (π • x) = P.v.φ ((P.v.embedding c).i x) :=
  (congrArg P.v.i (scalar_phi c x)).trans (P.v.scalar _).symm

theorem embed_kernels (n : ℕ) (a : P.B) (ha : (P.v.φ ^ n) a=0) :
    ∃ x, (P.v.embedding c).i x = a := by
  obtain ⟨t,ht⟩ := P.v.localTower.onto_torsion n a ha
  exact ⟨pointAt c n t,ht⟩

def switchedEmbedding : Embedding (((geometricLayers c B B₀).twisted (character root e)).comp j)
    (P.switched (ν := ν) e cyc) where
  i := (P.v.embedding c).i
  injective := (P.v.embedding c).injective
  act g x := by
    change (P.v.embedding c).i (character root e (ν (j g)) • primaryAction c (j g) x) =
      Away.operators cyc e (ν (j g)) (P.U g ((P.v.embedding c).i x))
    rw [Away.operator_scalar cyc e root diff (P.v.embedding c).i (P.embed_scalar c)]
    exact congrArg _ ((P.v.embedding c).act g x)

omit [DecidableEq ι] in
theorem switched_zero (lat : Away.Lattice (rational (P.switched (ν := ν) e cyc)) p) :
    Wild.kummer (P.switchedEmbedding c B B₀ root diff e cyc) V = ⊥ := by
  let com := Away.twist_commute cyc e (ν.comp j) P.U P.v.commute
  exact Away.kummer_zero (P.switchedEmbedding c B B₀ root diff e cyc) P.v.φ com
    (P.embed_scalar c) (primary c) (P.embed_kernels c)
    (Away.twist_finite cyc e (ν.comp j) P.U P.v.commute P.finite)
    (Away.of_lattice _ _ (Away.stable _ com) P.v.surj cyc lat) V

end LocalPoints

variable (H : Baseline Q (geometricLayers c B B₀)) (v : S)
  (changed : ¬ ∀ g, ν (A.loc v g) = 1) (P : LocalPoints Z (A.loc v) (O v))
  (cyc : (P.v.φ + 1)^p=1) (lat : Away.Lattice (rational (P.switched (ν := ν) e cyc)) p)

omit [DecidableEq ι] in
include changed lat in
theorem Baseline.changed_geometric :
    (H.places (character root e) v).toAddSubgroup =
      Wild.kummer (P.switchedEmbedding c B B₀ root diff e cyc) (O v) := by
  rw [P.switched_zero c B B₀ root diff e cyc lat,Baseline.places,dif_neg changed]
  rfl

def changedSequence :=
  ((geometricLayers c B B₀).sequence (character root e) (character (reduced_root B.ρ root) e)
    (character_lift root B.ρ e)).restrict (A.loc v)

set_option maxHeartbeats 500000 in
include H changed lat in
theorem Baseline.changed_finite :
    (LinearMap.range (positiveMap ((Q.fibre (character (reduced_root B.ρ root) e)).pos v))).toAddSubgroup =
      Wild.kummer (GoodPlace.finiteEmbedding (changedSequence (A := A) c B B₀ root e v)
        (P.switchedEmbedding c B B₀ root diff e cyc)) (O v) := by
  have fixed := (geometricLayers c B B₀).silent (character root e) (A.loc v)
    (character_low root diff e) (H.silent v changed)
  have inj := (changedSequence (A := A) c B B₀ root e v).mapH_injective (N := O v) fixed
  rw [Q.changed _ v changed,silent_image]
  ext x
  rw [GoodPlace.finite_iff,P.switched_zero c B B₀ root diff e cyc lat,AddSubgroup.mem_bot]
  exact ⟨fun h => by rw [show x = 0 from h,map_zero],fun h => inj (h.trans (map_zero _).symm)⟩

/- One input over the common splitting field identifies both conditions
of the actual switched diagram, including twists locally trivial at v. -/
set_option maxHeartbeats 500000 in
include H changed in
theorem Baseline.changed_all (C : Away.Common (ν.comp (A.loc v)) P.U P.v.φ) :
    ∀ e : ι → Fin p,
      (H.places (character root e) v).toAddSubgroup =
        Wild.kummer (P.switchedEmbedding c B B₀ root diff e cyc) (O v) ∧
      (LinearMap.range (positiveMap ((Q.fibre (character (reduced_root B.ρ root) e)).pos v))).toAddSubgroup =
        Wild.kummer (GoodPlace.finiteEmbedding (changedSequence (A := A) c B B₀ root e v)
          (P.switchedEmbedding c B B₀ root diff e cyc)) (O v) := by
  intro e
  have l := C.lattice cyc e (ν.comp (A.loc v)) P.U P.v.commute
  exact ⟨H.changed_geometric c B B₀ root diff e v changed P cyc l,
    H.changed_finite c B B₀ root diff e v changed P cyc l⟩

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.LocalPoints.switchedEmbedding
#print axioms Selmer.SwitchRing.LocalPoints.switched_zero
#print axioms Selmer.SwitchRing.Baseline.changed_geometric
#print axioms Selmer.SwitchRing.Baseline.changed_finite
#print axioms Selmer.SwitchRing.Baseline.changed_all
