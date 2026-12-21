import Bridge.PowerLocalSplitSupport

/-!
# Choosing marked prime factors in disjoint regions

Fix the outside part of a tame conductor and a finite list of eligible
prime and label pairs at each occupied position. A budget using the upper
endpoint at each position makes every combination a valid sample.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

/-- A region can be an interval, with the prescribed inertia and width
encoded by the finite set of pairs at that position. Empty sets are allowed. -/
structure Data (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet) (Y : ℝ)
    (ι : Type) [Fintype ι] where
  region : ι → Nat.Primes → Prop
  unique : ∀ {i j q}, region i q → region j q → i = j
  U : PrimeSet
  v : Nat.Primes → G
  outside : ∀ {i q}, q ∈ U → ¬region i q
  valid : ∀ q ∈ U, v q ∈ labels G S q
  pairs : ι → Finset (Nat.Primes × G)
  allowed : ∀ i z, z ∈ pairs i → region i z.1 ∧ z.2 ∈ labels G S z.1
  b : ι → ℝ
  upper : ∀ i z, z ∈ pairs i → (z.1.val : ℝ) ≤ b i
  budget : (Split.modulus U : ℝ) * ∏ i, b i ≤ Y

namespace Data
variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  {ι : Type} [Fintype ι] (D : Data G S Y ι)

abbrev Config := ∀ i, ↥(D.pairs i)

def pick (c : D.Config) (i : ι) : Nat.Primes := (c i).val.1

def mark (c : D.Config) (i : ι) : G := (c i).val.2

variable (c : D.Config)

theorem pick_region (i : ι) : D.region i (D.pick c i) :=
  (D.allowed i _ (c i).property).1

theorem mark_valid (i : ι) : D.mark c i ∈ labels G S (D.pick c i) :=
  (D.allowed i _ (c i).property).2

theorem pick_injective : Function.Injective (D.pick c) := by
  intro i j h
  exact D.unique (D.pick_region c i) (h.symm ▸ D.pick_region c j)

def sites : PrimeSet := D.U ∪ Finset.univ.image (D.pick c)

theorem mem_sites (q : Nat.Primes) :
    q ∈ D.sites c ↔ q ∈ D.U ∨ ∃ i, D.pick c i = q := by
  simp only [sites, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]

theorem pick_mem (i : ι) : D.pick c i ∈ D.sites c :=
  (D.mem_sites c _).mpr (.inr ⟨i, rfl⟩)

theorem fixed_mem {q : Nat.Primes} (h : q ∈ D.U) : q ∈ D.sites c :=
  (D.mem_sites c q).mpr (.inl h)

theorem sites_disjoint : Disjoint D.U (Finset.univ.image (D.pick c)) := by
  refine Finset.disjoint_left.mpr fun q hq h => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact D.outside hq (D.pick_region c i)

theorem modulus_sites :
    Split.modulus (D.sites c) = Split.modulus D.U * ∏ i, (D.pick c i).val := by
  rw [Split.modulus, sites, Finset.prod_union (D.sites_disjoint c),
    Finset.prod_image (D.pick_injective c).injOn]
  rfl

theorem bound : (Split.modulus (D.sites c) : ℝ) ≤ Y := by
  rw [D.modulus_sites c, Nat.cast_mul, Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => Nat.cast_nonneg _) (fun i _ => D.upper i _ (c i).property))
    (Nat.cast_nonneg _)).trans D.budget

private def put (q : Nat.Primes) : G :=
  if h : ∃ i, D.pick c i = q then D.mark c h.choose else D.v q

private theorem put_pick (i : ι) : D.put c (D.pick c i) = D.mark c i := by
  have h : ∃ j, D.pick c j = D.pick c i := ⟨i, rfl⟩
  rw [put, dite_eq_left h, D.pick_injective c h.choose_spec]

private theorem put_fixed {q : Nat.Primes} (h : q ∈ D.U) : D.put c q = D.v q := by
  rw [put, dite_eq_right]
  rintro ⟨i, rfl⟩
  exact D.outside h (D.pick_region c i)

private theorem put_valid (q : Nat.Primes) (h : q ∈ D.sites c) :
    D.put c q ∈ labels G S q := by
  rcases (D.mem_sites c q).mp h with hq | ⟨i, rfl⟩
  · rw [D.put_fixed c hq]
    exact D.valid q hq
  · rw [D.put_pick]
    exact D.mark_valid c i

def build : Sample G S Y :=
  Split.ofSupport (D.sites c) (D.put c) (D.put_valid c) (D.bound c)

theorem support_build : Split.support (D.build c) = D.sites c :=
  Split.support_ofSupport _ _ _ _

theorem modulus_build : (D.build c).1.val = Split.modulus D.U * ∏ i, (D.pick c i).val :=
  D.modulus_sites c

theorem value_pick (i : ι) :
    Split.value (D.build c) (D.pick c i) = D.mark c i := by
  rw [build, Split.value_ofSupport, ite_eq_left (D.pick_mem c i), D.put_pick]

theorem value_fixed {q : Nat.Primes} (h : q ∈ D.U) :
    Split.value (D.build c) q = D.v q := by
  rw [build, Split.value_ofSupport, ite_eq_left (D.fixed_mem c h), D.put_fixed c h]

theorem mem_region_build {i : ι} {q : Nat.Primes} (hr : D.region i q) :
    q ∈ Split.support (D.build c) ↔ D.pick c i = q := by
  rw [D.support_build, D.mem_sites]
  constructor
  · rintro (h | ⟨j, rfl⟩)
    · exact False.elim (D.outside h hr)
    · exact congrArg (D.pick c) (D.unique hr (D.pick_region c j))
  · exact fun h => .inr ⟨i, h⟩

theorem build_injective : Function.Injective D.build := by
  intro x y h
  funext i
  have he : D.pick y i = D.pick x i := by
    apply (D.mem_region_build y (D.pick_region x i)).mp
    rw [← h, D.support_build]
    exact D.pick_mem x i
  apply Subtype.ext
  refine Prod.ext he.symm ?_
  change D.mark x i = D.mark y i
  rw [← D.value_pick x i, h, ← he, D.value_pick]

def embedding : D.Config ↪ Sample G S Y := ⟨D.build, D.build_injective⟩

end Data
end ECPoints.PowerLocal.Box
