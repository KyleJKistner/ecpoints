import Bridge.PowerReplacementModeOrder

/-!
# Finite cyclic indexing of all required Fourier exponents

Collect vectors over ℤ/(p^(k+1)) by the cyclic subgroup they generate.
A common change of generator preserves the event that the radical
value equals one. This works already on the absolute Galois group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

open ECPoints.Curve.Record

variable (p : Nat.Primes) (k : ℕ) (T : PrimeSet)
local notation "N₀" => p.val ^ (k+1)
local notation "R₀" => Reading p (k+1) T


abbrev Directions := Set.range (Subgroup.zpowers : (R₀) → Subgroup (R₀))

def encode (u : Nat.Primes → ℕ) : R₀ :=
  fun i => Multiplicative.ofAdd (u i.val : ZMod (N₀))

def index (u : Nat.Primes → ℕ) : Directions p k T :=
  ⟨_,encode p k T u,rfl⟩

def exps (c : Directions p k T) (q : Nat.Primes) : ℕ :=
  if h : q ∈ T then (c.property.choose ⟨q,h⟩).toAdd.val else 0

theorem bounds (c : Directions p k T) :
    (∀ q, exps p k T c q < (N₀)) ∧ (∀ q ∉ T, exps p k T c q = 0) := by
  constructor
  · intro q
    unfold exps
    split
    · exact ZMod.val_lt _
    · exact pow_pos p.property.pos _
  · intro q h
    simp only [exps,h,↓reduceDIte]

theorem index_exps (c : Directions p k T) : index p k T (exps p k T c) = c := by
  have h : encode p k T (exps p k T c) = c.property.choose := by
    funext i
    simp only [encode,exps,i.property,↓reduceDIte,Subtype.coe_eta,ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  exact Subtype.ext ((congrArg Subgroup.zpowers h).trans c.property.choose_spec)

variable {p k T} {u v : Nat.Primes → ℕ}

theorem same_value (h : encode p k T u = encode p k T v) (g : GQ) :
    Mode.value p (k+1) T u g = Mode.value p (k+1) T v g := by
  refine Finset.prod_congr rfl ?_
  intro q hq
  have hc : (u q : ZMod (N₀)) = (v q : ZMod (N₀)) :=
    Multiplicative.ofAdd.injective (congrFun h ⟨q,hq⟩)
  have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
  have hr : (g (Mode.root p (k+1) q) / Mode.root p (k+1) q)^(N₀) = 1 := by
    rw [div_pow,← map_pow,Mode.root_pow,map_natCast]
    exact div_self (Nat.cast_ne_zero.mpr q.property.ne_zero)
  rw [pow_eq_pow_mod _ hr,pow_eq_pow_mod (v q) hr,he]

theorem encode_pow (p : Nat.Primes) (k : ℕ) (T : PrimeSet) (a : ℕ) (u : Nat.Primes → ℕ) :
    encode p k T (scaleMode a u) = encode p k T u ^ a := by
  funext i
  apply Multiplicative.toAdd.injective
  rw [Pi.pow_apply,toAdd_pow]
  change ((u i.val * a : ℕ) : ZMod (p.val^(k+1))) = a • (u i.val : ZMod (p.val^(k+1)))
  rw [Nat.cast_mul,nsmul_eq_mul,mul_comm]

theorem same_one (h : index p k T u = index p k T v) (g : GQ)
    (hu : Mode.value p (k+1) T u g = 1) : Mode.value p (k+1) T v g = 1 := by
  have h₁ : encode p k T v ∈ Subgroup.zpowers (encode p k T u) := by
    change encode p k T v ∈ (index p k T u).val
    rw [h]
    exact Subgroup.mem_zpowers _
  obtain ⟨a,ha : encode p k T u ^ a = encode p k T v⟩ :=
    mem_powers_iff_mem_zpowers.mpr h₁
  rw [← same_value ((encode_pow _ _ _ _ _).trans ha) g,scale_value,hu,one_pow]

theorem same_test (h : index p k T u = index p k T v) (g : GQ) :
    Mode.value p (k+1) T u g = 1 ↔ Mode.value p (k+1) T v g = 1 :=
  ⟨same_one h g,same_one h.symm g⟩

theorem select (p : Nat.Primes) (k : ℕ) (T : PrimeSet) (u : Nat.Primes → ℕ) (a : ℕ) :
    ∃ c : Directions p k T, ∀ g : GQ, Mode.value p (k+1) T u g ^ a = 1 ↔
      Mode.value p (k+1) T (exps p k T c) g = 1 := by
  let c := index p k T (scaleMode a u)
  refine ⟨c,fun g => ?_⟩
  rw [← scale_value]
  exact same_test (index_exps p k T c).symm g

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.bounds
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.index_exps
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.same_value
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.encode_pow
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.same_one
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.same_test
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.select
