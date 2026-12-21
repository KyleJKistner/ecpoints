import Bridge.PowerReplacementChoices
import Bridge.PowerReplacementPrimeLaw
import Bridge.PowerReplacementScreen

/-!
# Fully marked cyclic strata from disjoint prime bands

The input at each selected position is a set of good primes with
weights, a positive inertia order p^(n+1), and a positive total
weight of eligible primes. All inertia directions of that order and
all effective labels are sampled uniformly at each eligible prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 120000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (n : ℕ)

/-- One selected interval, before drawing a mark. -/
structure Panel where
  n : ℕ
  le : n ≤ d
  band : Split.Band
  good : ∀ q ∈ band.primes, ¬ bad E p q
  nonneg : ∀ q ∈ band.primes, 0 ≤ band.ω q
  positive : 0 < band.mass (Split.lower E p n)

namespace Panel
variable {E p d} (B : Panel E p d)

abbrev Y := Choice.Both p d B.n
abbrev K := Split.lower E p B.n
abbrev X := B.band.Selection B.K B.Y
abbrev q := B.band.readPrime B.K B.Y
abbrev weight := B.band.divide B.K B.Y

theorem inside (x : B.X) : B.q x ∈ B.band.primes := B.band.belongs _ _ x

theorem allowed (x : B.X) : ¬bad E p (B.q x) := B.good _ (B.inside x)

theorem spec (x : B.X) : width E p (B.q x) = 2 ∧ p.val^(B.n+1) ∣ (B.q x).val-1 :=
  (Split.lower_iff E p B.n _ (fun h => B.allowed x (.inl h))
    (by_contra fun h => B.allowed x (.inr h))).mp (B.band.splits _ _ x)

def mark (D : Orientation) (x : B.X) : Entry E p d :=
  Choice.entry E p d B.n D (B.q x) B.le (B.allowed x) (B.spec x).1 (B.spec x).2 x.2

theorem injective (D : Orientation) : Function.Injective (B.mark D) := by
  rintro ⟨q,a⟩ ⟨r,b⟩ eq
  have he : q = r := Subtype.ext (congrArg Entry.prime eq)
  subst r
  exact Prod.ext rfl (Choice.entry_injective E p d B.n D q.val B.le
    (B.allowed (q,a)) (B.spec (q,a)).1 (B.spec (q,a)).2 eq)

theorem reads : B.band.Reads B.K B.q B.weight :=
  B.band.restore _ _ (Choice.positive p d B.n B.le)

theorem pos : 0 < ∑ a, B.weight a := by rw [B.reads.total]; exact B.positive

theorem nonnegative (x : B.X) : 0 ≤ B.weight x :=
  B.band.nonnegative _ _ B.nonneg x

end Panel

variable (m : ℕ)

/-- A stratum has a fixed assignment for all unselected positions. -/
structure ArrayData where
  base : Assignment E p d
  panel : Fin m → Panel E p d
  disjoint : ∀ i j, i ≠ j → Disjoint (panel i).band.primes (panel j).band.primes
  fresh : ∀ i, Disjoint (panel i).band.primes base.kept

namespace ArrayData
variable {E p d m} (A : ArrayData E p d m) (D : Orientation)

abbrev X (i : Fin m) := (A.panel i).X

def strip : Strip E p d m A.X where
  base := A.base
  entry i := (A.panel i).mark D
  separate i j ne a b he := by
    have eq : (A.panel i).q a = (A.panel j).q b := he
    exact Finset.disjoint_left.mp (A.disjoint i j ne)
      ((A.panel i).inside a) (eq.symm ▸ (A.panel j).inside b)
  fresh i a := Finset.disjoint_left.mp (A.fresh i) ((A.panel i).inside a)
  w i := (A.panel i).weight
  nonneg i := (A.panel i).nonnegative
  pos i := (A.panel i).pos

theorem reads (i : Fin m) :
    (A.panel i).band.Reads (A.panel i).K ((A.strip D).intervals.prime i) ((A.strip D).w i) :=
  (A.panel i).reads

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Panel.injective
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.strip
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.reads
