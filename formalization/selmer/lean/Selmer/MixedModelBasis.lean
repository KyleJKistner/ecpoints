import Selmer.LocalCharts

/-!
# Coefficient maps from matched bases

For a surjection of commutative rings the coordinates reduce in the two
specified bases. These maps compose on the nose through intermediate
quotients. In particular, reducing the action and form matrices to the
residue field supplies the transition used for the source model.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel
open ContinuousFibre

section Coefficients
variable {R k W V J : Type*} [CommRing R] [CommRing k]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module k V]
  (ρ : R →+* k) (b : Basis J R W) (b₀ : Basis J k V)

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

theorem coordinates_surjective (hρ : Function.Surjective ρ) : Function.Surjective (coordinates ρ b b₀) := by
  intro y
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

omit [StarRing R] [StarRing k] in
theorem coordinates_comp {D U : Type*} [CommRing D] [AddCommGroup U] [Module D U]
    (π : k →+* D) (c : Basis J D U) (x : W) :
    coordinates π b₀ c (coordinates ρ b b₀ x) = coordinates (π.comp ρ) b c x := by
  apply c.ext_elem
  intro j
  rw [read,read,read,RingHom.comp_apply]

end Coefficients

variable {R k W V J Γ : Type*} [CommRing R] [Field k] [StarRing R] [StarRing k]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module k V] [Group Γ]
  {L : Γ →* Module.End R W} {L₀ : Γ →* Module.End k V}
  {f : Translation.Form R W} {f₀ : Translation.Form k V}
  {χ : Γ →* R} {χ₀ : Γ →* k}

/-- Test the two action matrices and the forms on basis vectors only. -/
def of_bases (ρ : R →+* k) (hρ : Function.Surjective ρ)
    (b : Basis J R W) (b₀ : Basis J k V)
    (hstar : ∀ a, ρ (star a) = star (ρ a))
    (act : ∀ g i j, ρ (b.repr (L g (b i)) j) = b₀.repr (L₀ g (b₀ i)) j)
    (pair : ∀ i j, ρ (f.pair (b i) (b j)) = f₀.pair (b₀ i) (b₀ j))
    (char : ∀ g, ρ (χ g) = χ₀ g) :
    Chart.Transition (coordinates ρ b b₀) f χ f₀ χ₀ L L₀ where
  ρ := ρ
  surj := hρ
  onto := coordinates_surjective ρ b b₀ hρ
  smul := coordinates_smul ρ b b₀
  act g := coordinates_linear ρ b b₀ _ _ (act g)
  pair := coordinates_pair ρ b b₀ hstar pair
  char := char

/-- Each localization is equipped with the same coefficient map. -/
def localize {p : W →+ V} (red : Chart.Transition p f χ f₀ χ₀ L L₀)
    {H : Type*} [Group H] (r : H →* Γ) :
    Chart.Transition p f (χ.comp r) f₀ (χ₀.comp r) (L.comp r) (L₀.comp r) where
  ρ := red.ρ
  surj := red.surj
  onto := red.onto
  smul := red.smul
  act g := red.act (r g)
  pair := red.pair
  char g := red.char (r g)

end Selmer.MixedModel

#print axioms Selmer.MixedModel.coordinates_surjective
#print axioms Selmer.MixedModel.coordinates_kernel
#print axioms Selmer.MixedModel.coordinates_comp
#print axioms Selmer.MixedModel.of_bases
#print axioms Selmer.MixedModel.localize
