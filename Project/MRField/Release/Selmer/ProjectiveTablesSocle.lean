import MRField.Release.Selmer.ProjectiveTablesFibre
import MRField.Release.Selmer.ContinuousFibreProjective

/-!
# Reduction of positive submodules

For a maximal ideal with a vanishing power, choose a nonzero socle
element. On any projective module its kernel is exactly the maximal
ideal times that module. Consequently every injection with projective
source remains injective after reduction. No finite generation assumption
on either module is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ProjectiveTables
open ContinuousFibre Boundary

variable {E V W : Type*} [CommRing E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] {m : Ideal E} [hm : m.IsMaximal] {n : ℕ}

theorem exists_socle (hn : m ^ n = ⊥) :
    ∃ r : E, ∀ a : E, r * a = 0 ↔ a ∈ m := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hn
    exact (hm.ne_top (top_unique (hn.le.trans bot_le))).elim
  | succ i ih =>
    by_cases h : m ^ i = ⊥
    · exact ih h
    obtain ⟨r,hr,hr0⟩ := (Submodule.ne_bot_iff (m ^ i)).mp h
    have kills (a : E) (ha : a ∈ m) : r * a = 0 := by
      have e := Ideal.mul_mem_mul hr ha
      rw [← pow_succ,hn,Ideal.mem_bot] at e
      exact e
    refine ⟨r, fun a => ⟨?_,kills a⟩⟩
    intro ha
    by_contra h
    obtain ⟨b,x,hx,e⟩ := hm.exists_inv h
    apply hr0
    calc
      r = r * (b * a + x) := by rw [e,mul_one]
      _ = 0 := by rw [mul_add,mul_left_comm,ha,kills x hx,mul_zero,add_zero]

omit hm in
theorem socle_annihilates {r : E} (hr : ∀ a : E, r * a = 0 ↔ a ∈ m)
    {x : V} (hx : x ∈ m • (⊤ : Submodule E V)) : r • x = 0 := by
  refine Submodule.smul_induction_on (p := fun z => r • z = 0) hx ?_ ?_
  · intro a ha y _
    rw [← mul_smul,(hr a).mpr ha,zero_smul]
  · intro x y h k
    rw [smul_add,h,k,add_zero]

omit hm in
theorem socle_iff [proj : Module.Projective E V] {r : E}
    (hr : ∀ a : E, r * a = 0 ↔ a ∈ m) (x : V) :
    r • x = 0 ↔ x ∈ m • (⊤ : Submodule E V) := by
  refine ⟨fun h => ?_,socle_annihilates hr⟩
  obtain ⟨s,hs⟩ := proj.out
  have eq : r • s x = 0 := by rw [← map_smul,h,map_zero]
  rw [← hs x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul ((hr _).mp ?_) Submodule.mem_top)
  exact congrArg (fun z : V →₀ E => z i) eq

theorem injective_mem (hn : m ^ n = ⊥) [Module.Projective E V]
    (f : V →ₗ[E] W) (hf : Function.Injective f) (x : V) :
    x ∈ m • (⊤ : Submodule E V) ↔ f x ∈ m • (⊤ : Submodule E W) := by
  obtain ⟨r,hr⟩ := exists_socle hn
  refine ⟨map_mem m f,fun h => (socle_iff hr x).mp (hf ?_)⟩
  rw [map_smul,map_zero]
  exact socle_annihilates hr h

theorem submodule_mem (hn : m ^ n = ⊥) {U : Submodule E V}
    [Module.Projective E U] (x : U) :
    x ∈ m • (⊤ : Submodule E U) ↔ x.val ∈ m • (⊤ : Submodule E V) :=
  injective_mem hn U.subtype U.subtype_injective x

variable {G S : Type*} [Group G] {A : Sites G S}
  {N : G → Filter G} {L : G →* Module.End E V} {O : ∀ v, A.D v → Filter (A.D v)}
  [Finite E] (hn : m ^ n = ⊥) {F : Diagram A L N O} (pos : ∀ v, (F.pos v).Terms)

include hn pos

theorem b_pointwise (x : F.B) :
    x ∈ m • (⊤ : Submodule E F.B) ↔
      x.val.1 ∈ m • (⊤ : Submodule E V) ∧
      (∀ v, x.val.2 v ∈ m • (⊤ : Submodule E V)) := by
  letI : ∀ v, Module.Projective E (F.pos v).u0 := fun v => (pos v).p0
  rw [b_mem]
  exact and_congr Iff.rfl (forall_congr' fun _ => submodule_mem hn _)

theorem x_pointwise (x : F.X) :
    x ∈ m • (⊤ : Submodule E F.X) ↔
      (∀ g, x.val.1 g ∈ m • (⊤ : Submodule E V)) ∧
      (∀ v g, x.val.2.1 v g ∈ m • (⊤ : Submodule E V)) ∧
      (∀ v, x.val.2.2 v ∈ m • (⊤ : Submodule E V)) := by
  letI : ∀ v, Module.Projective E (F.pos v).u1 := fun v => (pos v).p1
  rw [x_mem]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun v => ?_) Iff.rfl)
  rw [submodule_mem hn]
  simp only [fun_mem]

theorem y_pointwise (x : F.Y) :
    x ∈ m • (⊤ : Submodule E F.Y) ↔
      (∀ g h, x.val.1 g h ∈ m • (⊤ : Submodule E V)) ∧
      (∀ v g h, x.val.2.1 v g h ∈ m • (⊤ : Submodule E V)) ∧
      (∀ v g, x.val.2.2 v g ∈ m • (⊤ : Submodule E V)) := by
  letI : ∀ v, Module.Projective E (F.pos v).u2 := fun v => (pos v).p2
  rw [y_mem]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun v => ?_) Iff.rfl)
  rw [submodule_mem hn]
  simp only [fun_mem]

theorem z_pointwise (x : F.Z) :
    x ∈ m • (⊤ : Submodule E F.Z) ↔
      (∀ g h l, x.val.1 g h l ∈ m • (⊤ : Submodule E V)) ∧
      (∀ v g h l, x.val.2.1 v g h l ∈ m • (⊤ : Submodule E V)) ∧
      (∀ v g h, x.val.2.2 v g h ∈ m • (⊤ : Submodule E V)) := by
  letI : ∀ v, Module.Projective E (F.pos v).u3 := fun v => (pos v).p3
  rw [z_mem]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun v => ?_) Iff.rfl)
  rw [submodule_mem hn]
  simp only [fun_mem]

end Selmer.ProjectiveTables

#print axioms Selmer.ProjectiveTables.exists_socle
#print axioms Selmer.ProjectiveTables.injective_mem
#print axioms Selmer.ProjectiveTables.b_pointwise
#print axioms Selmer.ProjectiveTables.x_pointwise
#print axioms Selmer.ProjectiveTables.y_pointwise
#print axioms Selmer.ProjectiveTables.z_pointwise
