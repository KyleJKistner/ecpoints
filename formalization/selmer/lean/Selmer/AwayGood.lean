import Selmer.AwayReduction
import Selmer.GoodPlaceTower

/-!
# Geometric control at a changing prime of good reduction

Reduction is required only for the original geometric group. Each
twisted group is built on that group and tested by geometric coboundaries.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.GoodPlace
open SwitchRing KummerPreimage KummerPreimage.Tower

variable {Γ G A Y R T : Type*} [Group Γ] [Group G] [AddCommGroup A] [AddCommGroup Y]
    [CommRing R] [AddCommGroup T] [Module R T] {π : R}
    {M : Γ →* AddMonoid.End A} {U : G →* AddMonoid.End Y}
    {L : Γ →* Module.End R T} {N : Γ → Filter Γ} {O : G → Filter G}
    {W : Tower π L N M} (c : W.Compatible)
    {j : G →* Γ} (v : W.Place j U O)
    {B : Type*} [AddCommGroup B] {I : Subgroup G}
    (C : Reduction (division c v) I B)

include C in
theorem Reduction.fixedFinite : v.localTower.FixedFinite := by
  apply Set.Finite.of_finite_image _ (f := C.red) ?_
  · letI := C.finite
    apply (Set.finite_range (fun x : {b : B // C.fr b = b} => x.val)).subset
    rintro _ ⟨a,⟨ha,_⟩,rfl⟩
    exact ⟨⟨C.red a,(C.action a).symm.trans (congrArg C.red (ha _))⟩,rfl⟩
  · rintro a ⟨_,m,hm⟩ b ⟨_,n,hn⟩ e
    obtain ⟨x,rfl⟩ := v.localTower.onto_torsion m a hm
    obtain ⟨y,rfl⟩ := v.localTower.onto_torsion n b hn
    have eq : pointAt c m x = pointAt c n y := C.injective e
    exact congrArg (v.embedding c).i eq

end Selmer.GoodPlace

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
  (root : u ^ p = 1) (diff : u - 1 = π)

  (H : Baseline Q (geometricLayers c B B₀)) (v : S)
  (changed : ¬ ∀ g, ν (A.loc v g) = 1)
  {Y : Type} [AddCommGroup Y] {M : A.D v →* AddMonoid.End Y}
  (w : Z.Place (A.loc v) M (O v)) (finite : ∀ x, (Set.range fun g => M g x).Finite)
  {T : Type*} [AddCommGroup T] (C : GoodPlace.Reduction (GoodPlace.division c w) (A.inertia v) T)

def goodPoints : LocalPoints Z (A.loc v) (O v) where
  B := Y
  U := M
  v := w
  finite := finite
  torsion := C.fixedFinite c w

set_option maxHeartbeats 500000 in
include changed in
theorem Baseline.changed_good (cyc : (w.φ+1)^p=1)
    (gen : GoodPlace.Generates (O v) (A.inertia v) C.frLift)
    (hp : Irreducible p) (fin : Finite {b : T // (C.fr ^ p) b = b}) :
    let P := goodPoints c v w finite C
    ∀ e : ι → Fin p,
      (H.places (character root e) v).toAddSubgroup =
        Wild.kummer (P.switchedEmbedding c B B₀ root diff e cyc) (O v) ∧
      (LinearMap.range (positiveMap ((Q.fibre (character (reduced_root B.ρ root) e)).pos v))).toAddSubgroup =
        Wild.kummer (GoodPlace.finiteEmbedding (changedSequence (A := A) c B B₀ root e v)
          (P.switchedEmbedding c B B₀ root diff e cyc)) (O v) := by
  exact H.changed_all c B B₀ root diff v changed (goodPoints c v w finite C) cyc
    (C.common (ν.comp (A.loc v)) gen fin hp cyc)

end Selmer.SwitchRing

#print axioms Selmer.GoodPlace.Reduction.fixedFinite
#print axioms Selmer.SwitchRing.Baseline.changed_good
