import Bridge.ProcyclicSamplingPartial
import Bridge.ProcyclicSamplingTests

/-!
# Independent profiles conditional on all retained radical coordinates

The tested subset U is good away from p. The retained coordinates in T
outside U may include p and primes of bad reduction. The conditioning
event must be feasible for normalized probabilities. No division occurs
in the unconditional count.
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
    (n a : ℕ) (ha : a ≤ n+1) (T U : Finset Nat.Primes) (hUT : U ⊆ T)
    (hg : ∀ q ∈ U, q ≠ p ∧ Ramification.Good E q)
    (P : Joint E p n a ha T → Prop) (hP : Outside E p n a ha T U P)
    (pos : ∃ g, P g)
    (σ : Equiv.Perm (Reading p a U)) (j : U → ℕ) (hj : ∀ i, j i ≤ a)
    (flag : U → Option Bool)

local notation "J₀" => Joint E p n a ha T
local notation "read₀" => readPart E p n a ha T U hUT

def partAccepts (x : J₀) : Prop := Profile p a U j flag (σ ((read₀) x))

def conditioned (Q : J₀ → Prop) : ℚ :=
  (Nat.card {g : J₀ // P g ∧ Q g} : ℚ) / Nat.card {g : J₀ // P g}

include hg hP hj in
theorem partial_profile_count :
    Nat.card {g : J₀ // P g ∧ partAccepts E p n a ha T U hUT σ j flag g} *
      (p.val ^ a) ^ U.card =
      Nat.card {g : J₀ // P g} * ∏ i, wins p a (j i) (flag i) := by
  rw [← profile_card p a U j hj flag]
  exact partial_uniform E p n a ha T U hUT hg P hP σ (Profile p a U j flag)

include hg hP pos hj in
theorem partial_profile_probability :
    conditioned E p n a ha T P (partAccepts E p n a ha T U hUT σ j flag) =
      ∏ i, chance p a (j i) (flag i) := by
  obtain ⟨g,hg'⟩ := pos
  have h₀ : 0 < Nat.card {g : J₀ // P g} := by
    let _ : Nonempty {g : J₀ // P g} := ⟨⟨g,hg'⟩⟩
    exact Nat.card_pos
  have hn : (Nat.card {g : J₀ // P g} : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h₀.ne'
  have hp : ((p.val : ℚ) ^ a) ^ U.card ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero))
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => chance_eq p a (j i) (hj i) (flag i))
  rw [conditioned,he,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
    div_eq_div_iff hn hp,mul_comm (∏ i : U, (wins p a (j i) (flag i) : ℚ))]
  exact_mod_cast partial_profile_count E p n a ha T U hUT hg P hP σ j hj flag

def held (b v : Reading p a T) (x : J₀) : Prop :=
  widthZero E p n a ha T x ∧
    ∀ i : T, i.val ∉ U → observe E p n a ha T (Equiv.mulLeft b) x i = v i

theorem held_outside (b v : Reading p a T) :
    Outside E p n a ha T U (held E p n a ha T U b v) := by
  intro x y h h'
  have hx : linear E p n a ha T x = linear E p n a ha T y := Subtype.ext h
  rw [held,held,widthZero,widthZero,hx]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  change b i * coordinate _ (x.val.2 i) = v i ↔ b i * coordinate _ (y.val.2 i) = v i
  rw [h' i hi]


theorem conditioned_congr {Q R : J₀ → Prop} (h : ∀ g, P g → (Q g ↔ R g)) :
    conditioned E p n a ha T P Q = conditioned E p n a ha T P R := by
  have he : (fun g => P g ∧ Q g) = (fun g => P g ∧ R g) :=
    funext fun g => propext (and_congr_right (h g))
  unfold conditioned
  rw [he]

theorem conditioned_false :
    conditioned E p n a ha T P (fun _ => False) = 0 := by
  let _ : IsEmpty {g : J₀ // P g ∧ False} := ⟨fun g => g.property.2⟩
  rw [conditioned,Nat.card_of_isEmpty,Nat.cast_zero,zero_div]

variable (b v : Reading p a T)
    (feasible : ∃ g, held E p n a ha T U b v g)
    (r : T → ℕ) (hr : ∀ i, r i ≤ a) (status : T → Option Bool)

include hg feasible hr in
theorem held_profile :
    conditioned E p n a ha T (held E p n a ha T U b v)
      (accepts p a T E n ha (Equiv.mulLeft b) r status) =
    if ∀ i : T, i.val ∉ U → Request p a (r i) (status i) (v i)
    then ∏ i : U, chance p a (r (embed T U hUT i)) (status (embed T U hUT i))
    else 0 := by
  let φ := embed T U hUT
  let e := Equiv.mulLeft (fun i : U => b (φ i))
  let R := partAccepts E p n a ha T U hUT e (r ∘ φ) (status ∘ φ)
  split
  · rename_i h
    refine (conditioned_congr E p n a ha T (held E p n a ha T U b v) (R := R) ?_).trans
      (partial_profile_probability E p n a ha T U hUT hg _ (held_outside E p n a ha T U b v)
        feasible e (r ∘ φ) (fun i => hr (φ i)) (status ∘ φ))
    intro g h₁
    refine ⟨fun ht i => ht (φ i),?_⟩
    intro ht i
    by_cases hi : i.val ∈ U
    · exact ht ⟨i.val,hi⟩
    · rw [h₁.2 i hi]
      exact h i hi
  · rename_i h
    refine (conditioned_congr E p n a ha T (held E p n a ha T U b v) (R := fun _ => False)
      ?_).trans (conditioned_false E p n a ha T _)
    intro g h₁
    refine ⟨fun ht => h ?_,False.elim⟩
    intro i hi
    rw [← h₁.2 i hi]
    exact ht i

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.partial_profile_count
#print axioms ECPoints.Curve.Sampling.partial_profile_probability
#print axioms ECPoints.Curve.Sampling.held_outside
#print axioms ECPoints.Curve.Sampling.held_profile
