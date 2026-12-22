import Bridge.ProcyclicPrimeCount

/-!
# Rational conjugacy tests

A conjugacy-stable predicate is rational if its truth depends only on the
cyclic subgroup, independently of the chosen generator. A representative
exponent can always be chosen prime to any one designated prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology

variable {G : Type*} [Group G] {P Q : G → Prop}

def Generators (P : G → Prop) : Prop :=
  ∀ x y : G, Subgroup.zpowers x = Subgroup.zpowers y → (P x ↔ P y)

theorem Generators.not (h : Generators P) : Generators (fun x => ¬ P x) :=
  fun x y e => not_congr (h x y e)

theorem Generators.and (h : Generators P) (h' : Generators Q) :
    Generators (fun x => P x ∧ Q x) := fun x y e => and_congr (h x y e) (h' x y e)

theorem Generators.or (h : Generators P) (h' : Generators Q) :
    Generators (fun x => P x ∨ Q x) := fun x y e => or_congr (h x y e) (h' x y e)

theorem Generators.subgroup (H : Subgroup G) : Generators (fun x => x ∈ H) := by
  intro x y e
  change x ∈ H ↔ y ∈ H
  rw [← Subgroup.zpowers_le,← Subgroup.zpowers_le,e]

theorem Generators.pull {A : Type*} [Group A] (h : Generators P) (f : A →* G) :
    Generators (fun x => P (f x)) := by
  intro x y e
  apply h
  simpa only [MonoidHom.map_zpowers] using congrArg (Subgroup.map f) e

variable [Finite G]

theorem powers_of_generators {x y : G} (e : Subgroup.zpowers x = Subgroup.zpowers y) :
    ∃ n : ℕ, x ^ n = y ∧ n.Coprime (orderOf x) := by
  have hy : y ∈ Subgroup.zpowers x := e.symm ▸ Subgroup.mem_zpowers y
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hy)
  refine ⟨n,hn,mem_zpowers_pow_iff.mp ?_⟩
  rw [hn,← e]
  exact Subgroup.mem_zpowers x

theorem prime_power_lift (p : Nat.Primes) {x y : G}
    (e : Subgroup.zpowers x = Subgroup.zpowers y) :
    ∃ n : ℕ, ¬ p.val ∣ n ∧ x ^ n = y := by
  obtain ⟨n,hn,hc⟩ := powers_of_generators e
  by_cases hp : p.val ∣ n
  · refine ⟨n + orderOf x,?_,by rw [pow_add,pow_orderOf_eq_one,mul_one,hn]⟩
    intro he
    have h' : p.val ∣ orderOf x := by simpa using Nat.dvd_sub he hp
    exact p.property.not_dvd_one (hc ▸ Nat.dvd_gcd hp h' : p.val ∣ 1)
  · exact ⟨n,hp,hn⟩

theorem Generators.of_powers (h : ∀ (x : G) (n : ℕ), P x → P (x ^ n)) :
    Generators P := by
  intro x y e
  obtain ⟨n,hn,_⟩ := powers_of_generators e
  obtain ⟨m,hm,_⟩ := powers_of_generators e.symm
  exact ⟨fun hx => hn ▸ h x n hx,fun hy => hm ▸ h y m hy⟩

theorem Generators.of_factors {A : Type*} [Group A] (f : A →* G)
    (hf : Function.Surjective f) (h : ∀ (a : A) (n : ℕ), P (f a) → P (f (a ^ n))) :
    Generators P := by
  apply Generators.of_powers
  intro x n hx
  obtain ⟨a,rfl⟩ := hf x
  rw [← map_pow]
  exact h a n hx

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.Generators.subgroup
#print axioms ECPoints.Exclusion.PrimeIdeals.Generators.pull
#print axioms ECPoints.Exclusion.PrimeIdeals.powers_of_generators
#print axioms ECPoints.Exclusion.PrimeIdeals.prime_power_lift
#print axioms ECPoints.Exclusion.PrimeIdeals.Generators.of_factors
