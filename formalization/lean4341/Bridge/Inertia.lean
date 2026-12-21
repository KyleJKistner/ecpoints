import Bridge.TorsionFields
import Bridge.PrimeSubfield
import Bridge.Frequency
import OAI.NumberTheory.RankCircuits.XL.Seed.Nest
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Fixed fields in families with marked inertia

The input involves generators of the finite marking group, each of which
must occur in inertia outside every fixed finite set with probability
tending to one. The argument uses OpenAI's local restriction map and
inertia on the same algebraic closure as the elliptic curve.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open scoped Classical Topology

namespace ECPoints.Marked
open Reduction PrimeSubfield Frequency Filter IntermediateField
open OAI.NumberTheory.RankCircuits.XL North

variable {G : Type*} [Group G] {F : Fields} [IsGalois ℚ F]

def quotient (σ : Gal(F/ℚ) ≃* G) : GQ →* G :=
  σ.toMonoidHom.comp (AlgEquiv.restrictNormalHom F)

theorem kernel (σ : Gal(F/ℚ) ≃* G) :
    (quotient σ).ker = F.fixingSubgroup := by
  rw [← F.restrictNormalHom_ker]
  ext x
  simp [quotient, MonoidHom.mem_ker]

def inertiaImage (σ : Gal(F/ℚ) ≃* G) (q : Nat.Primes) : Subgroup G :=
  (inertia q).map ((quotient σ).comp (loc q))

theorem away (B : Fields) [FiniteDimensional ℚ B] :
    ∃ S : Finset Nat.Primes, ∀ q ∉ S, ∀ g ∈ inertia q, loc q g ∈ B.fixingSubgroup := by
  have h := Seed.eventual_inertia B.fixingSubgroup
    (B.fixingSubgroup_isOpen.mem_nhds B.fixingSubgroup.one_mem)
  have hf := eventually_cofinite.mp h
  refine ⟨hf.toFinset, fun q hq g hg => ?_⟩
  have hu := not_not.mp (mt hf.mem_toFinset.mpr hq)
  simpa using hu g hg (1 : GQ)

def Missing (σ : Gal(F/ℚ) ≃* G) (S : Finset Nat.Primes) (x : G) : Prop :=
  ∀ q ∉ S, x ∉ inertiaImage σ q

theorem obstruction (X : Finset G) (hX : Subgroup.closure (X : Set G) = ⊤)
    (B : Fields) [FiniteDimensional ℚ B] (hne : B ≠ ⊥) :
    ∃ S : Finset Nat.Primes, ∀ {L : Fields} [IsGalois ℚ L] (σ : Gal(L/ℚ) ≃* G),
      B ≤ L → ∃ x ∈ X, Missing σ S x := by
  obtain ⟨S,hS⟩ := away B
  refine ⟨S, fun {L} _ σ hb => ?_⟩
  by_contra! h
  have ht : B.fixingSubgroup.map (quotient σ) = ⊤ := by
    rw [eq_top_iff, ← hX, Subgroup.closure_le]
    intro x hx
    have he : ∃ q ∉ S, x ∈ inertiaImage σ q := by
      by_contra! h'
      exact h x hx h'
    obtain ⟨q,hq,g,hg,he⟩ := he
    exact ⟨loc q g, hS q hq g hg, he⟩
  have hk : (quotient σ).ker ≤ B.fixingSubgroup := by
    rw [kernel]
    exact fixingSubgroup_le hb
  have he := Subgroup.comap_map_eq_self hk
  rw [ht, Subgroup.comap_top] at he
  exact hne (by rw [← InfiniteGalois.fixedField_fixingSubgroup B, ← he,
    ← fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup])

variable {ι α : Type*} (L : ι → Fields) [∀ i, IsGalois ℚ (L i)]
  (σ : ∀ i, Gal(L i/ℚ) ≃* G)
  (X : Finset G) (hX : Subgroup.closure (X : Set G) = ⊤)
  (l : Filter α) (A : α → Finset ι) (w : α → ι → ℝ)
  (hw : ∀ a i, i ∈ A a → 0 ≤ w a i)

def Frequent : Prop :=
  ∀ S : Finset Nat.Primes, ∀ x ∈ X,
    Tendsto (fun a => mass (A a) (w a) (fun i => Missing (σ i) S x)) l (𝓝 0)

include hX hw in
theorem sparse (h : Frequent L σ X l A w)
    (B : Fields) [FiniteDimensional ℚ B] (hne : B ≠ ⊥) :
    Tendsto (fun a => mass (A a) (w a) (fun i => B ≤ L i)) l (𝓝 0) := by
  obtain ⟨S,hS⟩ := obstruction X hX B hne
  have ht := transfer (fun i => B ≤ L i) (fun _ => False)
    (fun x i => Missing (σ i) S x) l A w hw X (fun _ hf => hf.elim)
    (fun i hh hb => by
      obtain ⟨x,hx,hm⟩ := hS (σ i) hb
      exact hh x hx hm) (h S)
  have hz (a : α) : mass (A a) (w a) (fun _ => False) = 0 := by simp [mass]
  simpa only [hz,sub_zero] using ht

include hX hw in
theorem cyclic (h : Frequent L σ X l A w) (p : Nat.Primes)
    (B : Fields) (hc : Cyclic p.val B) :
    Tendsto (fun a => mass (A a) (w a) (fun i => B ≤ L i)) l (𝓝 0) := by
  let _ : FiniteDimensional ℚ B := FiniteDimensional.of_finrank_pos
    (by rw [hc.1]; exact p.property.pos)
  apply sparse L σ X hX l A w hw h B
  intro he
  have hh := hc.1
  rw [he] at hh
  exact p.property.ne_one (hh.symm.trans (IntermediateField.finrank_bot (F := ℚ) (E := QB)))

end ECPoints.Marked

#print axioms ECPoints.Marked.kernel
#print axioms ECPoints.Marked.obstruction
#print axioms ECPoints.Marked.sparse
#print axioms ECPoints.Marked.cyclic
