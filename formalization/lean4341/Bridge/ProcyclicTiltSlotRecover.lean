import Bridge.ProcyclicTiltSlotOrder

/-!
# Recover the entire dependent record from a proposed sorted description
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable (φ : ↥(MarkedSpace G X)) (K : Key G p d)
local notation "Q₂" => Site.selected p d π E S hp hG φ
local notation "J₂" => activeSites E p S hp hG d π φ
local notation "L₂" => slots p d π E S hp hG hb φ
local notation "A₂" => arrange p d π E S hp hG hb φ
local notation "B₂" => Tilt.Record.retained p d π E S hp hG φ
local notation "K₂" => readKey p d π E S hp hG hb φ

structure Matches (L : Tilt.Record.Slots p K.m) : Prop where
  full : Set.range L.prime = (↑(Q₂) : Set Nat.Primes)
  order : Antitone (L.power φ.val d π)
  ties : ∀ i j, i < j → (L.power φ.val d π) i = (L.power φ.val d π) j →
    (L.prime i).val < (L.prime j).val
  exterior : K.fixed = (B₂)
  seed : K.seed = L.base hG φ.val
  band : ∀ i, K.band i ∈ Intervals.indices X ∧ Box.interval X (K.band i) (L.prime i)
  tags : ∀ i, K.C i = inertiaType φ.val (L.prime i)
  seen : ∀ i (v : ↥K.fixed), K.labels i v =
    π (L.part hG φ.val i (North.loc v.val (North.frob v.val)))

theorem slots_ext {m : ℕ} {A B : Tilt.Record.Slots p m} (h : A.prime = B.prime) : A = B := by
  cases A
  cases B
  congr

local instance primeOrder : LinearOrder Nat.Primes :=
  inferInstanceAs (LinearOrder {q : ℕ // Nat.Prime q})


abbrev Placed (G : Type) [CommGroup G] (p : Nat.Primes) (d : ℕ) :=
  Σ k : Key G p d, Fin k.m → Nat.Primes

def identify : Placed G p d := ⟨(K₂),(L₂).prime⟩

def description {m : ℕ} (L : Tilt.Record.Slots p m) (B : Fin m → ℕ) :
    Placed G p d :=
  ⟨⟨m,(B₂),L.base hG φ.val,B,inertiaType φ.val ∘ L.prime,
    fun i v => π (L.part hG φ.val i (North.loc v.val (North.frob v.val)))⟩,L.prime⟩

theorem describe {m : ℕ} (L : Tilt.Record.Slots p m) (B : Fin m → ℕ) (large : 1 < X)
    (full : Set.range L.prime = (↑(Q₂) : Set Nat.Primes))
    (order : Antitone (L.power φ.val d π))
    (tie : ∀ i j, i < j → (L.power φ.val d π) i = (L.power φ.val d π) j →
      (L.prime i).val < (L.prime j).val)
    (bands : ∀ i, B i ∈ Intervals.indices X ∧ Box.interval X (B i) (L.prime i)) :
    description p d π E S hp hG φ L B = identify p d π E S hp hG hb φ := by
  have length := card_eq (Q₂) L.prime L.distinct full
  subst m
  have same : L = (L₂) :=
    slots_ext p (canonical (Q₂) (Pivot.degree p d π ∘ inertiaType φ.val)
      L.prime L.distinct full order tie)
  subst L
  have band : B = intervalIndex p d π E S hp hG hb φ := by
    funext i
    exact interval_unique large (bands i).1
      (interval_spec p d π E S hp hG hb φ i).1 (bands i).2
      (interval_spec p d π E S hp hG hb φ i).2
  subst B
  rfl


omit [Fintype G] in
theorem attach (m : ℕ) (F J : PrimeSet) (U T : GQ →* G)
    (B : Fin m → ℕ) (C D : Fin m → Subgroup G)
    (V : Fin m → ↥F → Sampling.Cyclic p (d+1)) (W : Fin m → Nat.Primes → Sampling.Cyclic p (d+1))
    (q : Fin m → Nat.Primes) (hf : F = J) (hu : U = T) (hc : ∀ i, C i = D i)
    (hv : ∀ i v, V i v = W i v.val) :
    (⟨⟨m,F,U,B,C,V⟩,q⟩ : Placed G p d) =
      ⟨⟨m,J,T,B,D,fun i v => W i v.val⟩,q⟩ := by
  subst J T
  have dc : D = C := (funext hc).symm
  subst D
  have dv : V = fun i v => W i v.val := funext fun i => funext (hv i)
  rw [dv]

theorem readback (L : Tilt.Record.Slots p K.m) (h : Matches p d π E S hp hG φ K L) :
    (⟨K,L.prime⟩ : Placed G p d) = description p d π E S hp hG φ L K.band :=
  attach p d K.m K.fixed (B₂) K.seed (L.base hG φ.val) K.band K.C
    (inertiaType φ.val ∘ L.prime) K.labels
    (fun i q => π (L.part hG φ.val i (North.loc q (North.frob q)))) L.prime
    h.exterior h.seed h.tags h.seen

variable [Fintype ↥(MarkedSpace G X)] (L : Tilt.Record.Slots p K.m)

theorem identify_draw (y : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K)) :
    (⟨K,(draw p d π E S hp hG hb K y).schedule.place⟩ : Placed G p d) =
    identify p d π E S hp hG hb y.val := by
  obtain ⟨u,hu⟩ := y
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  rfl

theorem recognition (large : 1 < X) (h : Matches p d π E S hp hG φ K L) :
    (K₂) = K ∧ ∀ y : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K),
      y.val = φ → ((draw p d π E S hp hG hb K y).schedule.place = L.prime) := by
  have e := (readback p d π E S hp hG φ K L h).trans
    (describe p d π E S hp hG hb φ L K.band large h.full h.order h.ties h.band)
  refine ⟨congrArg Sigma.fst e.symm,?_⟩
  intro y hy
  have ey := identify_draw p d π E S hp hG hb K y
  have ht := ey.trans ((congrArg (identify p d π E S hp hG hb) hy).trans e.symm)
  exact eq_of_heq (Sigma.mk.inj ht).2

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.slots_ext
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.describe
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.readback
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.identify_draw
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.recognition
