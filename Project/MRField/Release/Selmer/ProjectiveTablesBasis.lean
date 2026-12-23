import MRField.Release.Selmer.RowsJet

/-!
# Coefficient reduction from matched matrices

The two bases have the same index type. Reducing their coordinates
constructs the map of coefficient modules, gives its kernel and proves
surjectivity. Entrywise comparisons of the action matrices and of the
pairing matrices suffice for the map of representations with forms.
-/
set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace Selmer.ResidualRows.JetReduction
open Frobenius

variable {R k W V J : Type*} [CommRing R] [Field k] [Algebra k R]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module k V]
  (ρ : R →ₐ[k] k) (b : Basis J R W) (b₀ : Basis J k V)

def coordinates : W →+ V where
  toFun x := b₀.repr.symm (Finsupp.mapRange ρ (map_zero ρ) (b.repr x))
  map_zero' := by simp
  map_add' x y := by rw [map_add,Finsupp.mapRange_add (map_add ρ),map_add]

theorem read (x : W) (i : J) :
    b₀.repr (coordinates ρ b b₀ x) i = ρ (b.repr x i) := by
  simp [coordinates]

theorem coordinates_self (i : J) : coordinates ρ b b₀ (b i) = b₀ i := by
  apply b₀.repr.injective
  simp [coordinates,Finsupp.mapRange_single]

theorem coordinates_smul (a : R) (x : W) :
    coordinates ρ b b₀ (a • x) = ρ a • coordinates ρ b b₀ x := by
  apply b₀.ext_elem
  intro i
  rw [read,map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply,read,
    smul_eq_mul,smul_eq_mul,map_mul]

theorem coordinates_surjective : Function.Surjective (coordinates ρ b b₀) := by
  intro y
  have hρ : Function.Surjective ρ := fun a => ⟨algebraMap k R a,ρ.commutes a⟩
  obtain ⟨v,hv⟩ := Finsupp.mapRange_surjective ρ (map_zero ρ) hρ (b₀.repr y)
  exact ⟨b.repr.symm v,by simp [coordinates,hv]⟩

theorem coordinates_kernel (x : W) :
    coordinates ρ b b₀ x = 0 ↔ x ∈ RingHom.ker ρ • (⊤ : Submodule R W) := by
  constructor
  · intro h
    have r (i : J) : b.repr x i ∈ RingHom.ker ρ := by
      rw [RingHom.mem_ker,← read ρ b b₀,h,map_zero,Finsupp.zero_apply]
    rw [← b.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (r i) Submodule.mem_top
  · intro h
    refine Submodule.smul_induction_on (p := fun y => coordinates ρ b b₀ y = 0) h ?_ ?_
    · intro a ha y _
      rw [coordinates_smul,RingHom.mem_ker.mp ha,zero_smul]
    · intro y z hy hz
      rw [map_add,hy,hz,add_zero]

theorem coordinates_linear (T : W →ₗ[R] W) (U : V →ₗ[k] V)
    (compare : ∀ i j, ρ (b.repr (T (b i)) j) = b₀.repr (U (b₀ i)) j) (x : W) :
    coordinates ρ b b₀ (T x) = U (coordinates ρ b b₀ x) := by
  induction b.mem_span x using Submodule.span_induction with
  | mem y h =>
    obtain ⟨i,rfl⟩ := h
    rw [coordinates_self]
    apply b₀.ext_elem
    intro j
    rw [read, compare]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add,map_add,hy,hz,map_add,map_add]
  | smul r y _ hy => rw [map_smul,coordinates_smul,coordinates_smul,map_smul,hy]

variable [StarRing R] [StarRing k] {f : Translation.Form R W} {f₀ : Translation.Form k V}

theorem coordinates_pair (hstar : ∀ a, ρ (star a) = star (ρ a))
    (pair : ∀ i j, ρ (f.pair (b i) (b j)) = f₀.pair (b₀ i) (b₀ j)) (x y : W) :
    ρ (f.pair x y) = f₀.pair (coordinates ρ b b₀ x) (coordinates ρ b b₀ y) := by
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [coordinates_self]
    induction b.mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      rw [coordinates_self,pair]
    | zero => simp
    | add y z _ _ hy hz =>
      rw [Bar.add_right,map_add,hy,hz,map_add,Bar.add_right]
    | smul r y _ hy =>
      rw [f.smul_right,map_mul,hstar,hy,coordinates_smul,f₀.smul_right]
  | zero => simp
  | add u v _ _ hu hv => rw [f.add,map_add,hu,hv,map_add,f₀.add]
  | smul r u _ hu => rw [f.smul,map_mul,hu,coordinates_smul,f₀.smul]

variable {Γ Λ ι : Type*} [Group Γ] [Group Λ]
  {c : Cochain f Γ ι} {π : Λ →* Γ} {L₀ : Λ →* Module.End k V}

/-- Construct the reduction data entirely from a choice of bases, the
coefficient homomorphism and identities on matrix entries. -/
def of_bases (hstar : ∀ a, ρ (star a) = star (ρ a))
    (act : ∀ g i j, ρ (b.repr (c.L (π g) (b i)) j) = b₀.repr (L₀ g (b₀ i)) j)
    (pair : ∀ i j, ρ (f.pair (b i) (b j)) = f₀.pair (b₀ i) (b₀ j)) :
    JetReduction c π f₀ L₀ where
  ρ := ρ
  p := coordinates ρ b b₀
  surj := coordinates_surjective ρ b b₀
  kernel x := (coordinates_kernel ρ b b₀ x).mp
  act g := coordinates_linear ρ b b₀ _ _ (act g)
  pair := coordinates_pair ρ b b₀ hstar pair

/-- Compatibility with a nondegenerate residual form forces
semilinearity of an additive coefficient reduction. -/
theorem smul_of_pair (D : JetReduction c π f₀ L₀)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0) (a : R) (x : W) :
    D.p (a • x) = D.ρ a • D.p x := by
  apply sub_eq_zero.mp
  apply nondeg
  intro y
  obtain ⟨z,rfl⟩ := D.surj y
  rw [Bar.sub_left, f₀.smul, ← D.pair, ← D.pair, f.smul, map_mul, sub_self]

/-- One nonzero pair already detects the action of the involution
on the residue field. -/
theorem star_of_pair [TrivialStar k] (D : JetReduction c π f₀ L₀)
    (nonzero : ∃ x y, f₀.pair x y ≠ 0) (a : R) :
    D.ρ (star a) = D.ρ a := by
  have hs (x y : W) : D.ρ (star (f.pair x y)) = D.ρ (f.pair x y) := by
    have e := D.pair y x
    rw [f.skew x y, f₀.skew (D.p x) (D.p y), map_neg,
      star_trivial (f₀.pair (D.p x) (D.p y)), ← D.pair] at e
    exact neg_injective e
  obtain ⟨u,v,h⟩ := nonzero
  obtain ⟨x,rfl⟩ := D.surj u
  obtain ⟨y,rfl⟩ := D.surj v
  have eq := hs (a • x) y
  rw [f.smul,star_mul,map_mul,map_mul,hs,D.pair,mul_comm] at eq
  exact mul_right_cancel₀ h eq

theorem star_of_nondegenerate [TrivialStar k] [Nontrivial V] (D : JetReduction c π f₀ L₀)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0) (a : R) :
    D.ρ (star a) = D.ρ a := by
  apply D.star_of_pair _ a
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  refine ⟨x,?_⟩
  by_contra! h
  exact hx (nondeg x h)

theorem plane_nondegenerate (x : k × k)
    (hx : ∀ y, (Translation.plane k).pair x y = 0) : x = 0 := by
  apply Prod.ext
  · simpa [Translation.plane] using hx (0,1)
  · simpa [Translation.plane] using hx (1,0)

end Selmer.ResidualRows.JetReduction

#print axioms Selmer.ResidualRows.JetReduction.coordinates_surjective
#print axioms Selmer.ResidualRows.JetReduction.coordinates_kernel
#print axioms Selmer.ResidualRows.JetReduction.of_bases
#print axioms Selmer.ResidualRows.JetReduction.smul_of_pair
#print axioms Selmer.ResidualRows.JetReduction.star_of_nondegenerate
#print axioms Selmer.ResidualRows.JetReduction.plane_nondegenerate
