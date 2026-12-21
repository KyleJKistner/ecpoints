import Bridge.ProcyclicSamplingDisjoint

/-!
# The actual label vector under any cut on the linear coordinate

The recorded vector uses the chosen primitive root at level k.
Postcomposing by any permutation allows known translates, changes of
generator or any fixed combination of them.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (hp : 3 ≤ p.val) (hc : common E p n k T = cut (level p n))

abbrev Reading := T → Multiplicative (ZMod (p.val ^ k))
local notation "S₀" => LinearImage E p n
local notation "A₀" => Reading p k T
local notation "J₀" => Joint E p n k hk T

def decode : Vector p k T ≃ Reading p k T :=
  Equiv.piCongrRight fun _ => (coordinate (p.val ^ k)).toEquiv

theorem decode_eq (v : Vector p k T) (i : T) :
    zeta (p.val ^ k) ^ (decode p k T v i).toAdd.val = ((v i).val : QB) :=
  coordinate_eq _ _

theorem decode_encode (z : A₀) :
    decode p k T (fun i => encode (p.val ^ k) (z i)) = z := by
  funext i
  exact (MulEquiv.ofBijective _ (encode_bijective (p.val ^ k))).symm_apply_apply (z i)

theorem reading_card :
    Nat.card (Reading p k T) = (p.val ^ k) ^ T.card := by
  rw [← Nat.card_congr (decode p k T),Vector,labels_card,Nat.card_eq_fintype_card,
    Fintype.card_coe]

variable (σ : Equiv.Perm (Reading p k T))
def observe (x : J₀) : A₀ := σ (decode p k T x.val.2)
def linear (x : J₀) : S₀ := (separate E p n k hk T x).1

theorem observe_read (g : BaseGal p n) :
    observe E p n k hk T σ ((pair E p n k T hk).rangeRestrict g) =
      σ (fun i => coordinate (p.val ^ k) (labels p n k hk T g i)) := rfl

theorem observe_shift (b : A₀) (g : BaseGal p n) (i : T) :
    observe E p n k hk T (Equiv.mulLeft b) ((pair E p n k T hk).rangeRestrict g) i =
      b i * coordinate (p.val ^ k) (labels p n k hk T g i) := rfl

variable (P : LinearImage E p n → Prop)

include hp hc in
theorem label_equiv :
    ∃ e : J₀ ≃ S₀ × A₀,
      ∀ x, e x = (linear E p n k hk T x, observe E p n k hk T σ x) := by
  let b := Equiv.ofBijective _ ((separate_iff E p n k hk T hp).mpr hc)
  exact ⟨b.trans (Equiv.prodCongr (Equiv.refl _) ((decode p k T).trans σ)),fun _ => rfl⟩

include hp hc in
theorem label_event (Q : A₀ → Prop) :
    Nat.card {x : J₀ // P (linear E p n k hk T x) ∧ Q (observe E p n k hk T σ x)} =
      Nat.card {u : S₀ // P u} * Nat.card {v : A₀ // Q v} := by
  obtain ⟨e,he⟩ := label_equiv E p n k hk T hp hc σ
  let f : {x : J₀ // P (linear E p n k hk T x) ∧ Q (observe E p n k hk T σ x)} ≃
      {y : S₀ × A₀ // P y.1 ∧ Q y.2} := e.subtypeEquiv (fun x => by rw [he])
  rw [Nat.card_congr (f.trans Equiv.subtypeProdEquivProd),Nat.card_prod]


include hp hc in
theorem label_single (v : A₀) :
    Nat.card {x : J₀ // P (linear E p n k hk T x) ∧ observe E p n k hk T σ x = v} =
      Nat.card {u : S₀ // P u} := by
  let _ : Unique {w : A₀ // w = v} := ⟨⟨⟨v,rfl⟩⟩,fun w => Subtype.ext w.property⟩
  have hl : Nat.card {w : A₀ // w = v} = 1 := Nat.card_unique
  rw [label_event E p n k hk T hp hc σ P (fun w => w = v),hl,mul_one]

include hp hc in
theorem label_total :
    Nat.card {x : J₀ // P (linear E p n k hk T x)} =
      Nat.card {u : S₀ // P u} * (p.val ^ k) ^ T.card := by
  obtain ⟨e,he⟩ := label_equiv E p n k hk T hp hc (Equiv.refl _)
  let f : {x : J₀ // P (linear E p n k hk T x)} ≃
      {y : S₀ × A₀ // P y.1} := e.subtypeEquiv (fun x => by rw [he])
  rw [Nat.card_congr (f.trans Equiv.prodSubtypeFstEquivSubtypeProd),Nat.card_prod,reading_card]

include hp hc in
theorem label_ratio (v : A₀) :
    Nat.card {x : J₀ // P (linear E p n k hk T x)} =
      Nat.card {x : J₀ // P (linear E p n k hk T x) ∧ observe E p n k hk T σ x = v} *
        (p.val ^ k) ^ T.card := by
  rw [label_single E p n k hk T hp hc σ P v,label_total E p n k hk T hp hc P]

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.decode_eq
#print axioms ECPoints.Curve.Sampling.decode_encode
#print axioms ECPoints.Curve.Sampling.reading_card
#print axioms ECPoints.Curve.Sampling.observe_read
#print axioms ECPoints.Curve.Sampling.observe_shift
#print axioms ECPoints.Curve.Sampling.label_equiv
#print axioms ECPoints.Curve.Sampling.label_event
#print axioms ECPoints.Curve.Sampling.label_single
#print axioms ECPoints.Curve.Sampling.label_total
#print axioms ECPoints.Curve.Sampling.label_ratio
