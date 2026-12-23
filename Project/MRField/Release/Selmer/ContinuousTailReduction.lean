import MRField.Release.Selmer.ContinuousTailExact
import MRField.Release.Selmer.SplittingTransfer
import MRField.Release.Selmer.ProjectiveTablesSocle

/-!
# Reduction of continuous bar cochains in all degrees

A surjective additive coefficient map commuting with the action induces
a surjective cochain map. With the residue kernel assumption it detects
residual zero in each degree. For the positive summands, projectivity
of their coefficient submodules makes the restriction of the kernel
calculation valid as well.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive Boundary ContinuousFibre ProjectiveTables

variable {E V k W G : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    [Field k] [AddCommGroup W] [Module k W] {N : G → Filter G}
    (p : V →+ W) {m : Ideal E}

def reduce (N : G → Filter G) (n : ℕ) : Co E V N n →+ Co k W N n where
  toFun x := ⟨p ∘ x.val,fun t => (x.property t).mono fun _ h => congrArg p h⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero p)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add p _ _)

variable {p}
    (surj : Function.Surjective p)
    (ker : ∀ x, p x = 0 ↔ x ∈ multiples m V)

include surj in
theorem reduce_onto (N : G → Filter G) (n : ℕ) :
    Function.Surjective (reduce (E := E) (k := k) p N n) := by
  intro y
  obtain ⟨x,hx,e⟩ := c1_lift surj (show LC₁ _ y.val from y.property)
  exact ⟨⟨x,hx⟩,Subtype.ext (funext e)⟩

include ker in
theorem reduce_zero [Finite E] (n : ℕ) (x : Co E V N n) :
    reduce (k := k) p N n x = 0 ↔ x ∈ multiples m _ := by
  rw [c1_mem]
  constructor
  · intro h t
    exact (ker _).mp (congrFun (congrArg Subtype.val h) t)
  · intro h
    exact Subtype.ext (funext fun t => (ker _).mpr (h t))

variable [Group G] {L : G →* Module.End E V} {L₀ : G →* Module.End k W}
    (act : ∀ g x, p (L g x) = L₀ g (p x))

theorem internal_reduce (p : V →+ W) (n : ℕ) (f : Args G n → V) (g : G) (a : Args G n) :
    p (internal n f g a) = internal n (p ∘ f) g a := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [internal,map_sub,ih]
    rfl

include act in
theorem bar_reduce (n : ℕ) (f : Args G n → V) :
    p ∘ bar L n f = bar L₀ n (p ∘ f) := by
  funext t
  simp only [Function.comp_apply,bar,map_sub,act,internal_reduce]

include act in
theorem reduce_d (μ : MulCont N) (a : LC₁ N L) (a₀ : LC₁ N L₀) (n : ℕ) (x : Co E V N n) :
    reduce p N (n+1) (d L μ a n x) = d L₀ μ a₀ n (reduce p N n x) :=
  Subtype.ext (bar_reduce act n x.val)

open ResidualSplitting

include surj ker act in
def comparison [Finite E] (μ : MulCont N) (a : LC₁ N L) (a₀ : LC₁ N L₀) (n : ℕ) :
    Comparison m (d L μ a n) (d L μ a (n+1)) (d L₀ μ a₀ n) (d L₀ μ a₀ (n+1)) where
  prev := reduce p N n
  reduce := reduce p N (n+1)
  onto_prev := reduce_onto surj _ _
  onto y _ := reduce_onto surj _ _ y
  kernel := reduce_zero ker _
  comm := reduce_d act μ a a₀ n
  closed y := by rw [← reduce_d act,reduce_zero ker]

/-- Vanishing of ordinary continuous cohomology with field coefficients. -/
def Vanishes {P Q D : Type*} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    [AddCommGroup D] [Module k D] (f : P →ₗ[k] Q) (g : Q →ₗ[k] D) : Prop :=
  ∀ x, g x = 0 → ∃ y, f y = x

include surj ker act in
theorem exact_of_field [Finite E] (μ : MulCont N) (a : LC₁ N L) (a₀ : LC₁ N L₀) (n : ℕ)
    (v : Vanishes (d L₀ μ a₀ n) (d L₀ μ a₀ (n+1))) :
    Tail.ExactMod m (d L μ a n) (d L μ a (n+1)) := by
  let C := comparison surj ker act μ a a₀ n
  intro x hx
  obtain ⟨y,hy⟩ := v _ ((C.closed x).mpr hx)
  obtain ⟨z,rfl⟩ := C.onto_prev y
  exact ⟨z,(C.kernel _).mp (by rw [map_sub,C.comm,hy,sub_self])⟩

section Positive

variable (U : Submodule E V) (U₀ : Submodule k W)
    (red : ∀ x ∈ U, p x ∈ U₀) (onto : ∀ y ∈ U₀, ∃ x ∈ U, p x = y)
    (stable : ∀ g x, x ∈ U → L g x ∈ U)
    (stable₀ : ∀ g x, x ∈ U₀ → L₀ g x ∈ U₀)

def reducePos (N : G → Filter G) (n : ℕ) :
    Pos U N n →+ Pos U₀ N n where
  toFun x := ⟨p ∘ x.val,fun t => (x.property.1 t).mono fun _ h => congrArg p h,
    fun t => red _ (x.property.2 t)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero p)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add p _ _)

include onto in
omit [Group G] in
theorem reducePos_onto (N : G → Filter G) (n : ℕ) :
    Function.Surjective (reducePos U U₀ red N n) := by
  let q (x : U) : U₀ := ⟨p x.val,red _ x.property⟩
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,e⟩ := onto y.val y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  intro y
  let z := (values1Iso U₀ _).symm y
  obtain ⟨x,hx,e⟩ := c1_lift hq (show LC₁ _ z.val from z.property)
  exact ⟨values1Iso U _ ⟨x,hx⟩,Subtype.ext (funext fun i => congrArg Subtype.val (e i))⟩

include ker in
omit [Group G] in
theorem reducePos_zero [Finite E] [m.IsMaximal] {l : ℕ} (nil : m^l = ⊥)
    [Module.Projective E U] (n : ℕ) (x : Pos U N n) :
    reducePos U U₀ red N n x = 0 ↔ x ∈ multiples m _ := by
  rw [equiv_mem m (values1Iso U _),c1_mem]
  constructor
  · intro h t
    rw [submodule_mem nil]
    exact (ker _).mp (congrFun (congrArg Subtype.val h) t)
  · intro h
    apply Subtype.ext
    funext t
    exact (ker _).mpr ((submodule_mem nil _).mp (h t))

include act in
theorem reducePos_d (μ : MulCont N) (a : LC₁ N L) (a₀ : LC₁ N L₀)
    (n : ℕ) (x : Pos U N n) :
    reducePos U U₀ red N (n+1) (posD L U μ a stable n x) =
      posD L₀ U₀ μ a₀ stable₀ n (reducePos U U₀ red N n x) :=
  Subtype.ext (bar_reduce act n x.val)

include onto ker act red in
theorem positive_exact_of_field [Finite E] [m.IsMaximal] {l : ℕ} (nil : m^l = ⊥)
    [Module.Projective E U] (μ : MulCont N) (a : LC₁ N L) (a₀ : LC₁ N L₀) (n : ℕ)
    (v : Vanishes (posD L₀ U₀ μ a₀ stable₀ n) (posD L₀ U₀ μ a₀ stable₀ (n+1))) :
    Tail.ExactMod m (posD L U μ a stable n) (posD L U μ a stable (n+1)) := by
  intro x hx
  have hz := (reducePos_zero ker U U₀ red nil _ _).mpr hx
  rw [reducePos_d act U U₀ red stable stable₀ μ a a₀] at hz
  obtain ⟨y,hy⟩ := v _ hz
  obtain ⟨z,rfl⟩ := reducePos_onto U U₀ red onto N n y
  refine ⟨z,(reducePos_zero ker U U₀ red nil _ _).mp ?_⟩
  rw [map_sub,reducePos_d act U U₀ red stable stable₀ μ a a₀,hy,sub_self]

end Positive
end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.comparison
#print axioms Selmer.ContinuousTail.exact_of_field
#print axioms Selmer.ContinuousTail.positive_exact_of_field
