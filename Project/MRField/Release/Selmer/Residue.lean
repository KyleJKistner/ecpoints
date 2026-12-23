import MRField.Release.Selmer.Reciprocity

/-!
# From the action on roots of local units to a marked probe

C models the local unit group over an algebraic closure, F its residue
units, G a local Galois group, and P the additive exponent group with a
chosen generator 1. The map into the coefficient ring R sends 1 to 1.
The assumptions concern lifts, reduction and action on actual units.
The unramified generator, its Frobenius reading and the multiplicative
law of the additive marking are derived, including the choice of sign.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Residue
open Boundary Reciprocity

variable {R Γ S : Type*} [CommRing R] [Group Γ]
  {A : Sites Γ S} {χ : Γ →* R} {v : S}

/-- A residue-field model at one mark. The finite local quotient records
the action on unramified p-th roots of units. The last hypothesis is a
primitive residue-field element, whose powers contain the chosen
reduction of ζ_p. -/
structure Data (A : Sites Γ S) (χ : Γ →* R) (v : S) where
  G : Type
  [groupG : Group G]
  C : Type
  [groupC : CommGroup C]
  F : Type
  [groupF : CommGroup F]
  P : Type
  [groupP : AddCommGroupWithOne P]
  q : ℕ
  p : ℕ
  e : ℕ
  hp : 0 < p
  hq : q ≠ 1
  size : q = 1 + p * e
  trivial : ∀ g, χ (A.loc v g) = 1
  gen : ∀ g, ∃ (n : ℕ) (s : A.D v), s ∈ A.inertia v ∧ g = A.fr v ^ n * s
  π : G →* A.D v
  onto : Function.Surjective π
  L : G →* Monoid.End C
  ρ : C →* F
  frobenius : ∃ g, π g = A.fr v ∧ ∀ a, ρ (L g a) = ρ a ^ q
  inertia : ∀ s ∈ A.inertia v, ∃ g, π g = s ∧ ∀ a, ρ (L g a) = ρ a
  unit : ℕ → C
  fixed : ∀ a : ℕ, a.Coprime q → ∀ g, L g (unit a) = unit a
  mul : ∀ a b : ℕ, a.Coprime q → b.Coprime q → unit (a*b) = unit a * unit b
  congr : ∀ a b : ℕ, a.Coprime q → a ≡ b [MOD q] → ρ (unit a) = ρ (unit b)
  root : ℕ → C
  power : ∀ a : ℕ, a.Coprime q → root a ^ p = unit a
  record : ∀ a : ℕ, a.Coprime q → ∀ g h, π g = π h → L g (root a) = L h (root a)
  ζ : P → C
  add : ∀ x y, ζ (x+y) = ζ x * ζ y
  injective : Function.Injective (fun x => ρ (ζ x))
  torsion : ∀ x, ζ x ^ p = 1
  exhaust : ∀ z : C, z ^ p = 1 → ∃ x, ζ x = z
  μ : ∀ g x, L g (ζ x) = ζ x
  ι : P →+ R
  one : ι 1 = 1
  primitive : ∃ a : ℕ, a.Coprime q ∧
    (∀ n : ℕ, ρ (unit a) ^ n = 1 → p * e ∣ n) ∧ (∃ j : ℕ, ρ (ζ 1) = ρ (unit a) ^ j)

attribute [instance] Data.groupG Data.groupC Data.groupF Data.groupP

namespace Data
variable (D : Data A χ v)

theorem inject : Function.Injective D.ζ := fun _ _ h => D.injective (congrArg D.ρ h)

@[simp] theorem zero : D.ζ 0 = 1 := by
  have h := D.add 0 0
  rw [zero_add] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

theorem exists_exponent (a : ℕ) (s : A.D v) :
    ∃ n : D.P, a.Coprime D.q → ∀ g, D.π g = s → D.ζ n = D.L g (D.root a) / D.root a := by
  by_cases h : a.Coprime D.q
  · obtain ⟨g,rfl⟩ := D.onto s
    have tors : (D.L g (D.root a) / D.root a)^D.p = 1 := by
      rw [div_pow, ← map_pow, D.power a h, D.fixed a h, div_self']
    obtain ⟨x,hx⟩ := D.exhaust _ tors
    refine ⟨x,fun _ k hk => ?_⟩
    rw [hx, D.record _ h g k hk.symm]
  · exact ⟨0,fun hc => (h hc).elim⟩

def exponent (a : ℕ) (s : A.D v) : D.P := (D.exists_exponent a s).choose

theorem action {a : ℕ} (ha : a.Coprime D.q) (g : D.G) :
    D.ζ (D.exponent a (D.π g)) = D.L g (D.root a) / D.root a :=
  (D.exists_exponent a _).choose_spec ha g rfl


theorem exponent_add {a : ℕ} (ha : a.Coprime D.q) (s t : A.D v) :
    D.exponent a (s*t) = D.exponent a s + D.exponent a t := by
  obtain ⟨g,rfl⟩ := D.onto s
  obtain ⟨h,rfl⟩ := D.onto t
  have hμ := D.μ g (D.exponent a (D.π h))
  rw [D.action ha h, map_div] at hμ
  have comp : D.L (g*h) (D.root a) = D.L g (D.L h (D.root a)) := by rw [map_mul]; rfl
  apply D.inject
  rw [← map_mul, D.action ha, D.add, D.action ha, D.action ha h, ← hμ, comp,
    mul_comm, div_mul_div_cancel]

theorem exponent_unit {a : ℕ} (ha : a.Coprime D.q) (s : A.D v) (hs : s ∈ A.inertia v) :
    D.exponent a s = 0 := by
  obtain ⟨g,rfl,he⟩ := D.inertia s hs
  apply D.injective
  dsimp only
  rw [D.action ha, map_div, he, div_self', D.zero, map_one]

/-- Arithmetic Frobenius multiplies the p-th root by a^((q−1)/p)
in residue units, with the positive exponent. -/
theorem power_residue {a : ℕ} (ha : a.Coprime D.q) :
    D.ρ (D.ζ (D.exponent a (A.fr v))) = D.ρ (D.unit a) ^ D.e := by
  obtain ⟨g,hg,hF⟩ := D.frobenius
  rw [← hg, D.action ha, map_div, hF, D.size, pow_add, pow_one, mul_comm, mul_div_cancel_right,
    pow_mul, ← map_pow, D.power a ha]

theorem power_unit {a : ℕ} (ha : a.Coprime D.q) (n : ℕ) :
    D.unit (a^n) = D.unit a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    have h := D.mul 1 1 (Nat.coprime_one_left _) (Nat.coprime_one_left _)
    rw [one_mul] at h
    exact mul_left_cancel ((mul_one _).trans h).symm
  | succ n ih => rw [pow_succ, D.mul _ _ (ha.pow_left _) ha, ih, pow_succ]



theorem represents_one :
    ∃ a : ℕ, a.Coprime D.q ∧ D.exponent a (A.fr v) = 1 := by
  obtain ⟨a,ha,ord,j,hj⟩ := D.primitive
  have h : D.ρ (D.unit a) ^ (D.p * j) = 1 := by
    rw [Nat.mul_comm, pow_mul, ← hj, ← map_pow, D.torsion, map_one]
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left D.hp (ord _ h)
  refine ⟨a^m,ha.pow_left _,D.injective ?_⟩
  dsimp only
  rw [D.power_residue (ha.pow_left _), D.power_unit ha, map_pow, ← pow_mul, Nat.mul_comm, hj, hm]

def read (a : ℕ) : R :=
  if a.Coprime D.q then D.ι (D.exponent a (A.fr v)) else 0

theorem read_coprime {a : ℕ} (ha : a.Coprime D.q) :
    D.read a = D.ι (D.exponent a (A.fr v)) := if_pos ha

theorem read_congr {a b : ℕ} (h : a ≡ b [MOD D.q]) : D.read a = D.read b := by
  have eq : a.Coprime D.q ↔ b.Coprime D.q := by unfold Nat.Coprime; rw [h.gcd_eq]
  by_cases ha : a.Coprime D.q
  · rw [D.read_coprime ha, D.read_coprime (eq.mp ha)]
    apply congrArg D.ι
    apply D.injective
    dsimp only
    rw [D.power_residue ha, D.power_residue (eq.mp ha), D.congr _ _ ha h]
  · simp [read, ha, mt eq.mpr ha]

theorem read_mul {a b : ℕ} (ha : a.Coprime D.q) (hb : b.Coprime D.q) :
    D.read (a*b) = D.read a + D.read b := by
  have hab := (ha.symm.mul_right hb.symm).symm
  rw [D.read_coprime hab, D.read_coprime ha, D.read_coprime hb, ← map_add]
  apply congrArg D.ι
  apply D.injective
  dsimp only
  rw [D.add, map_mul, D.power_residue hab, D.power_residue ha, D.power_residue hb,
    D.mul _ _ ha hb, map_mul, mul_pow]

def label : Label R where
  q := D.q
  proper := D.hq
  η := D.read
  congr := D.read_congr
  one := by
    have h := D.read_mul (Nat.coprime_one_left _) (Nat.coprime_one_left _)
    rw [one_mul] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  mul := D.read_mul
  generator := by
    obtain ⟨a,ha,he⟩ := D.represents_one
    exact ⟨a,ha,by rw [D.read_coprime ha, he, D.one]⟩

/-- Assemble a mark without assuming its Kummer values, the exponent
formula or the scalar invariant at a ramified prime. -/
def mark : Mark A χ v where
  label := D.label
  trivial := D.trivial
  generate := D.gen
  κ a g := D.ι (D.exponent a g)
  add ha g h := by rw [D.exponent_add ha, map_add]
  unit ha g hg := by rw [D.exponent_unit ha g hg, map_zero]
  frobenius ha := (D.read_coprime ha).symm

end Data
end Selmer.Residue

#print axioms Selmer.Residue.Data.action
#print axioms Selmer.Residue.Data.exponent_add
#print axioms Selmer.Residue.Data.exponent_unit
#print axioms Selmer.Residue.Data.power_residue
#print axioms Selmer.Residue.Data.represents_one
#print axioms Selmer.Residue.Data.read_congr
#print axioms Selmer.Residue.Data.read_mul
#print axioms Selmer.Residue.Data.mark

