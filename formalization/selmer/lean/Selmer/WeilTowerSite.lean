import Selmer.WeilLocal

/-!
# One simultaneous local witness for a global tower

The choice in GeometricPlaces and the two positives in the chart are
formed from the same local points and the same diagonal presentation.
The residual dimension is measured against the fixed space of the
original residual action. The silent choice also works at fixed places.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilTower
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage
open SwitchRing Boundary Normalize ResidualRows KummerPreimage.Tower Module

variable {R k Γ S W I ι : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k]
  [Group Γ] [AddCommGroup W] [Module k W] [Finite W] [Nontrivial W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p : ℕ} [NeZero p] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p}
  {Q : FixedDiagram A N O a ν} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι p)) (I → GroupRing R (Switches ι p))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι p)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι p)) →+ W}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {J U E : Type} [CommRing J] [AddCommGroup U] [Module J U] [AddCommGroup E]
  {π : J} {m : ℕ} {Jact : Γ →* Module.End J U} {geom : Γ →* AddMonoid.End E}
  {Z : Tower π Jact N geom} {c : Z.Compatible}
  {B : Level π m Jact (specialized a ν 1)} {B₀ : Level π 1 Jact L₀}
  {digits : Digits π} {hm : 0 < m}

structure Site (c : Z.Compatible) (B : Level π m Jact (specialized a ν 1))
    (B₀ : Level π 1 Jact L₀) (Q : FixedDiagram A N O a ν) (G : Diagram A L₀ N O)
    (red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀)
    (digits : Digits π) (hm : 0 < m) (v : S) (e : ℕ) where
  retained : Submodule J (FibreSubgroup.H1 ((primaryAction c).comp (A.loc v)) (O v))
  choice : AtTower c B B₀ (A.loc v) (O v) digits hm (Q.base.local_mul v)
    (Q.base.pos v) retained
  divisible : ∀ x ∈ retained, ∃ y ∈ retained, π • y = x
  chart : Chart redV (RingHom.ker red.ρ) f (χ.comp (A.loc v)) f₀
    (χ₀.comp (A.loc v)) (Q.source.pos v) (G.pos v)
  rank : finrank k (LinearMap.ker (FibreSubgroup.principal (L₀.comp (A.loc v)))) +
    e ≤ finrank k (positiveAt G v)

namespace Site
variable (c B B₀ Q G red digits hm)

def silent (v : S) (base : Q.base.pos v = Positive.silent _ _)
    (res : G.pos v = Positive.silent _ _)
    (fixed : ∀ w, (∀ g, L₀ (A.loc v g) w = w) → w = 0) :
    Site c B B₀ Q G red digits hm v 0 := by
  let d := WeilLocal.Place.zero Q G red (geometricLayers c B B₀) v base res fixed
  exact ⟨⊥,by rw [base]; exact AtTower.silent fixed,d.divisible,d.chart,d.rank⟩

variable [StarRing J] [IsDomain J] [CharZero J] [WfDvdMonoid J]
  {F : Translation.Form J U} {ψ : Γ →* J}

set_option maxHeartbeats 2500000 in
/-- Work at an arbitrary fixed place using the geometric decomposition.
Residual scalar vanishing follows from the nontrivial residual module. -/
def geometric (kill : B.ρ (π ^ m) = 0)
    (square : ∀ t, redV (embed (Switches ι p) (B.p t)) = B₀.p t)
    {n : ℕ} (nil : RingHom.ker red.ρ ^ n = ⊥)
    (sc : ∀ t, red.ρ (scalar (Switches ι p) (B.ρ t)) = B₀.ρ t)
    (pair : ∀ x y, scalar (Switches ι p) (B.ρ (F.pair x y)) =
      f.pair (embed (Switches ι p) (B.p x)) (embed (Switches ι p) (B.p y)))
    (char : ∀ g, scalar (Switches ι p) (B.ρ (ψ g)) = χ g)
    (complete : Complete π) (uniform : Uniformizer π)
    (v : S) (fixed : ∀ g, ν (A.loc v g) = 1)
    (P : LocalPoints Z (A.loc v) (O v)) [Finite (P.v.localTower.quotient 1)]
    (s : WeilLocal.Data P.v.localTower F (ψ.comp (A.loc v)))
    (base : Q.base.pos v = ((P.data c digits).decomposition complete uniform).positive
      (Tower.Place.localLevel B (A.loc v)))
    (res : G.pos v = ((P.data c digits).decomposition complete uniform).positive
      (Tower.Place.localLevel B₀ (A.loc v))) :
    Site c B B₀ Q G red digits hm v
      (Fintype.card ((P.data c digits).decomposition complete uniform).U) := by
  let d := WeilLocal.Place.ofTower Q G red c B B₀ hm kill (Wild.residue_zero B₀)
    square nil sc pair char digits complete uniform v fixed P s base res
  refine ⟨(P.data c digits).infinite,?_,d.divisible,d.chart,d.rank⟩
  rw [base]
  exact AtTower.geometric P complete uniform

end Site

/-- The defect e is the free local Kummer rank at a geometric site. -/
abbrev Family (c : Z.Compatible) (B : Level π m Jact (specialized a ν 1))
    (B₀ : Level π 1 Jact L₀) (Q : FixedDiagram A N O a ν) (G : Diagram A L₀ N O)
    (red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀)
    (digits : Digits π) (hm : 0 < m) (e : S → ℕ) :=
  ∀ v, Site c B B₀ Q G red digits hm v (e v)

namespace Family
variable {e : S → ℕ} (C : Family c B B₀ Q G red digits hm e)

def places : GeometricPlaces c B B₀ Q digits hm where
  retained v _ := (C v).retained
  choice v _ := (C v).choice

def charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ Q.source G :=
  fun v => (C v).chart

theorem divisible (v : S) (fixed : ∀ g, ν (A.loc v g) = 1) :
    ∀ x ∈ C.places.retained v fixed, ∃ y ∈ C.places.retained v fixed, π • y = x :=
  (C v).divisible

include C in
theorem positive {d : S → ℕ} (tate : ∀ v, d v ≤
    finrank k (LinearMap.ker (FibreSubgroup.principal (L₀.comp (A.loc v))))) :
    ∀ v, d v + e v ≤ finrank k (positiveAt G v) :=
  fun v => (Nat.add_le_add_right (tate v) _).trans (C v).rank

include C in
theorem dims (euler : ∀ v, finrank k (HAt A L₀ O v) =
    2 * (finrank k (LinearMap.ker (FibreSubgroup.principal (L₀.comp (A.loc v)))) + e v)) :
    ∀ v, finrank k (HAt A L₀ O v) ≤ 2 * finrank k (positiveAt G v) :=
  fun v => (euler v).le.trans (Nat.mul_le_mul_left _ (C v).rank)

end Family
end Selmer.WeilTower

#print axioms Selmer.WeilTower.Site.silent
#print axioms Selmer.WeilTower.Site.geometric
#print axioms Selmer.WeilTower.Family.places
#print axioms Selmer.WeilTower.Family.charts
#print axioms Selmer.WeilTower.Family.divisible
#print axioms Selmer.WeilTower.Family.positive
#print axioms Selmer.WeilTower.Family.dims
