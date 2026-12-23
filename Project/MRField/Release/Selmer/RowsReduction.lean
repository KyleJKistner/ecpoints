import MRField.Release.Selmer.ResidualRows

/-!
# Passage from the residue field chase to the integral radical test

All maps here are the entrywise reductions of cochains. Neither a lift
of a cohomology class nor a reduction theorem for cohomology is assumed.
Degree-one representatives only need to lift as cochains.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows

open Primitive Filter Bar Boundary RawFibre Subcomplex

variable {E k V W Γ S : Type*} [CommRing E] [Field k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  (A : Sites Γ S) (p : V →+ W) (ρ : E →+* k)

def one (x : One A V) : One A W :=
  (p ∘ x.1, fun v => p ∘ x.2.1 v, p ∘ x.2.2)

def two : Two A V →+ Two A W where
  toFun z := (fun g h => p (z.1 g h), fun v g h => p (z.2.1 v g h),
    fun v g => p (z.2.2 v g))
  map_zero' := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g h; exact map_zero p
    · funext v g h; exact map_zero p
    · funext v g; exact map_zero p
  map_add' z t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g h; exact map_add p _ _
    · funext v g h; exact map_add p _ _
    · funext v g; exact map_add p _ _

def three (z : Three A V) : Three A W :=
  (fun g h l => p (z.1 g h l), fun v g h l => p (z.2.1 v g h l),
    fun v g h => p (z.2.2 v g h))

def top (z : A.Top E) : A.Top k :=
  (fun g h l => ρ (z.1 g h l), fun v g h => ρ (z.2 v g h))

variable {p ρ} {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  (act : ∀ g x, p (L g x) = L₀ g (p x))

include act in
theorem diff_map (x : One A V) : two A p (diff A L x) = diff A L₀ (one A p x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext g h
  · simp only [diff,one,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      d1, Function.comp_apply, map_add, map_sub, act]
  · funext j
    simp only [diff,one,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      d1,MonoidHom.comp_apply,Function.comp_apply, map_add, map_sub, act]
  · simp only [diff,one,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      d0,MonoidHom.comp_apply,Function.comp_apply,map_sub,act]

include act in
theorem upper_map (z : Two A V) : three A p (upper A L z) = upper A L₀ (two A p z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext g h j
    simp only [three,upper,d2,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      map_add,map_sub,act]
  · funext v g h j
    simp only [three,upper,d2,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      MonoidHom.comp_apply,map_add,map_sub,act]
  · funext v g h
    simp only [three,upper,d1,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      MonoidHom.comp_apply, Pi.sub_apply, map_add,map_sub,act]

include act in
theorem upper_zero {z : Two A V} (hz : upper A L z = 0) : upper A L₀ (two A p z) = 0 := by
  rw [← upper_map A act, hz]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext g h j; exact map_zero p
  · funext v g h j; exact map_zero p
  · funext v g h; exact map_zero p

variable [StarRing E] [StarRing k]
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  (pair : ∀ x y, ρ (f.pair x y) = f₀.pair (p x) (p y))

include act pair in
theorem left_map (z : Two A V) (x : One A V) :
    top A ρ (left A f L z x) = left A f₀ L₀ (two A p z) (one A p x) := by
  apply Prod.ext
  · funext g h j
    simp only [top,left,cup21,two,one,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Function.comp_apply,pair,act]
  · funext v g h
    simp only [top,left,cup11,cup20,two,one,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      MonoidHom.comp_apply, Function.comp_apply,Pi.add_apply,map_add,pair,act]


variable {A} {X : Submodule E (One A V)} {Y : Submodule E (Two A V)}
  {X₀ : Submodule k (One A W)} {Y₀ : Submodule k (Two A W)} {I : Ideal E}

/-- One-sided termwise reduction hypotheses, without surjectivity in
degree two or any lifting assumption on cohomology. -/
structure Terms (A : Sites Γ S) (p : V →+ W) (I : Ideal E)
    (X : Submodule E (One A V)) (Y : Submodule E (Two A V))
    (X₀ : Submodule k (One A W)) (Y₀ : Submodule k (Two A W)) : Prop where
  lift : ∀ x : X₀, ∃ a : X, one A p a.val = x.val
  reduce : ∀ z : Y, two A p z.val ∈ Y₀
  kernel : ∀ z : Y, two A p z.val = 0 → z ∈ I • (⊤ : Submodule E Y)

variable [TrivialStar k]
  {B₀ : Submodule k (W × (S → W))} {U : Submodule k (AtOne A W)}
  {χ₀ : Γ →* k} {tr : A.Top E →ₗ[E] E} {tr₀ : A.Top k →ₗ[k] k}
  {N : Γ → Filter Γ} {M : ∀ v, A.D v → Filter (A.D v)}
  (hρ : ∀ r ∈ I, ρ r = 0)
  (trace : ∀ z, tr₀ (top A ρ z) = ρ (tr z))
  (terms : Terms A p I X Y X₀ Y₀)
  (stable : ∀ x : X, diff A L x.val ∈ Y)
  (cont : Admissible A L₀ X₀ Y₀ B₀ f₀ χ₀ N M)
  (kill : Descends A χ₀ tr₀ N M)
  (sim : ∀ g x y, f₀.pair (L₀ g x) (L₀ g y) = χ₀ g * f₀.pair x y)
  (stable₀ : ∀ x : X₀, diff A L₀ x.val ∈ Y₀)
  (shape : Shape A L₀ X₀ Y₀ N U)
  (tateDual : LocalDuality A L₀ M f₀ tr₀)
  (lag : Maximal A L₀ M U f₀ tr₀)
  (pt : CompactDuality A L₀ N M f₀ tr₀)


include act pair hρ trace terms cont kill sim stable₀ shape tateDual lag pt in
/-- The integral radical hypothesis of Selmer.Arithmetic.construct.
The proof reduces the test on closed elements and lifts a primitive.
All weakly closed degree-one tests used below are supplied by terms.lift. -/
theorem radical_over (z : Y) (dz : upper A L z.val = 0)
    (test : ∀ x : X, restrict A L X Y stable x ∈ I • (⊤ : Submodule E Y) →
      tr (left A f L z.val x.val) ∈ I) :
    ∃ x, z - restrict A L X Y stable x ∈ I • (⊤ : Submodule E Y) := by
  let t : Y₀ := ⟨two A p z.val, terms.reduce z⟩
  have dt : upper A L₀ t.val = 0 := upper_zero A act dz
  have ht : ∀ x : X₀, restrict A L₀ X₀ Y₀ stable₀ x = 0 →
      tr₀ (left A f₀ L₀ t.val x.val) = 0 := by
    intro x dx
    obtain ⟨a,ha⟩ := terms.lift x
    have da : restrict A L X Y stable a ∈ I • (⊤ : Submodule E Y) := by
      apply terms.kernel
      rw [restrict_val, diff_map A act, ha]
      exact congrArg Subtype.val dx
    change tr₀ (left A f₀ L₀ (two A p z.val) x.val) = 0
    rw [← ha, ← left_map A act pair, trace]
    exact hρ _ (test a da)
  obtain ⟨x,dx⟩ := radical cont kill sim stable₀ shape tateDual lag pt t dt ht
  obtain ⟨a,ha⟩ := terms.lift x
  refine ⟨a,terms.kernel _ ?_⟩
  change two A p (z.val - diff A L a.val) = 0
  rw [map_sub, diff_map A act, ha, sub_eq_zero]
  exact congrArg Subtype.val dx.symm

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.radical_over
