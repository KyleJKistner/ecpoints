import Selmer.LineElimination

/-!
# The one-class test field

Construct the actual quotient used in each test by recording one
cocycle over the joint finite action. There is no independence
assumption on these data, and only one extra factor of p in the degree.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Primitive Trials Filter Fintype
open scoped Classical

variable {Γ G C : Type} [Group Γ] [Group G] [CommGroup C] {k : Type*} [Field k]
  {A : Plane Γ k} {η : Γ →* C} {z x : Γ → k}

/-- The old finite quotient carries the triangular action, the width
character and (when needed) the degree-p cyclotomic character. -/
structure Record (A : Plane Γ k) (η : Γ →* C) (z x : Γ → k)
    (G : Type) [Group G] where
  ρ : Γ →* G
  left : ∀ g h, ρ g = ρ h → A.l g = A.l h
  right : ∀ g h, ρ g = ρ h → A.m g = A.m h
  upper : ∀ g h, ρ g = ρ h → A.b g = A.b h
  level : ∀ g h, ρ g = ρ h → η g = η h
  scalar : ∀ g h, ρ g = ρ h → z g = z h
  closed : A.Closed x

namespace Record
variable (M : Record A η z x G)

def relation : Con Γ where
  r g h := M.ρ g = M.ρ h ∧ x g = x h
  iseqv := ⟨fun _ => ⟨rfl,rfl⟩,fun e => ⟨e.1.symm,e.2.symm⟩,
    fun e f => ⟨e.1.trans f.1,e.2.trans f.2⟩⟩
  mul' := by
    intro a b c d h t
    exact ⟨by rw [map_mul,map_mul,h.1,t.1],
      by rw [M.closed,M.closed,h.2,t.2,M.right a b h.1]⟩

abbrev Q := M.relation.Quotient

def π : Γ →* M.Q := M.relation.mk'

theorem onto : Function.Surjective M.π := Con.mk'_surjective

theorem eq_iff (g h : Γ) : M.π g = M.π h ↔ M.ρ g = M.ρ h ∧ x g = x h :=
  M.relation.eq

def plane : Plane M.Q k where
  l := M.relation.lift A.l fun g h e => M.left g h e.1
  m := M.relation.lift A.m fun g h e => M.right g h e.1
  b g := Con.liftOn g A.b fun a b h => M.upper a b h.1
  mul g h := Con.induction_on₂ g h (fun a b => A.mul a b)

def character : M.Q →* C := M.relation.lift η fun g h e => M.level g h e.1
def value (u : M.Q) : k := Con.liftOn u x fun _ _ e => e.2
def cyclotomic (u : M.Q) : k := Con.liftOn u z fun g h e => M.scalar g h e.1
def old : M.Q →* G := M.relation.lift M.ρ fun _ _ e => e.1

theorem injection : Function.Injective (fun u => (M.old u,M.value u)) := by
  intro a b h
  obtain ⟨g,rfl⟩ := M.onto a
  obtain ⟨s,rfl⟩ := M.onto b
  exact (M.eq_iff g s).mpr (Prod.mk.inj h)

theorem finite [Finite G] [Finite k] : Finite M.Q := Finite.of_injective _ M.injection

theorem degree [Finite G] [Finite k] : Nat.card M.Q ≤ Nat.card G * Nat.card k := by
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective _ M.injection

theorem continuous {N : Γ → Filter Γ} (old : LC₁ N M.ρ) (hx : LC₁ N x) : LC₁ N M.π :=
  fun g => ((old g).and (hx g)).mono fun h e => (M.eq_iff h g).mpr e

theorem unramified (u : Γ) (old : M.ρ u = 1) (hx : x u = 0) : M.π u = 1 := by
  have e := M.closed 1 1
  rw [one_mul,map_one,one_mul] at e
  have z1 : x 1 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  rw [← map_one M.π,M.eq_iff,old,map_one,hx,z1]
  exact ⟨rfl,rfl⟩

theorem det (h : A.Determinant η) : M.plane.Determinant M.character :=
  fun g => Con.induction_on g (fun a => h a)

theorem cyc (h : A.Cyclotomic η z) : M.plane.Cyclotomic M.character M.cyclotomic := by
  intro tr
  obtain ⟨s,gen,hs⟩ := h (fun g => tr (M.π g))
  refine ⟨M.π s,fun g => Con.induction_on g (fun a => gen a),?_⟩
  rcases hs with h|⟨nz,add,van⟩
  · exact Or.inl h
  exact Or.inr ⟨nz,fun g t => Con.induction_on₂ g t (fun a b => add a b),
    fun g => Con.induction_on g (fun a => van a)⟩

end Record

namespace Process
variable {Ω H : Type*} [Fintype Ω] (B : Process Ω H Γ) (μ : Law Ω)

/-- An analytic input only for bounded-degree quotients with a known
ramification set. The indicator tested may be any class event on the
width-one fibre. -/
def Comparison (A : Plane Γ k) (η : Γ →* C) (N : Γ → Filter Γ)
    (inertia : Γ → Prop) (d : ℕ) (ε : ℚ) (i : ℕ) (a : Ω) : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (π : Γ →* Q), Function.Surjective π →
    Nat.card Q ≤ d → LC₁ N π → (∀ u, inertia u → π u = 1) →
    ∀ W : Q → Prop, (∀ g, W (π g) ↔ A.Width η g) →
    ∀ T : Q → Prop, (∀ g, W g → ∀ s : Q, T (s*g*s⁻¹) ↔ T g) →
      μ.mass (fun b => B.seen i b = B.seen i a ∧ T (π (B.fr i b))) ≤
        ((card {g : {g // W g} // T g.val} : ℚ) / card {g // W g} + ε) *
          μ.mass (fun b => B.seen i b = B.seen i a)

theorem realize [Finite k] [Finite G] {ε : ℚ} {i d : ℕ} {a : Ω}
    {N : Γ → Filter Γ} {inertia : Γ → Prop}
    (M : Record A η z x G) (size : Nat.card G * Nat.card k ≤ d)
    (lc : LC₁ N M.ρ) (hx : LC₁ N x)
    (support : ∀ u, inertia u → M.ρ u = 1 ∧ x u = 0)
    (det : A.Determinant η) (cyc : A.Cyclotomic η z)
    (width : ∀ b, B.seen i b = B.seen i a → A.Width η (B.fr i b))
    (cmp : B.Comparison μ A η N inertia d ε i a) :
    B.Compared μ A z x ε i a := by
  letI : Finite M.Q := M.finite
  letI : Fintype M.Q := Fintype.ofFinite _
  refine ⟨M.Q,C,inferInstance,inferInstance,inferInstance,M.plane,M.π,M.character,
    M.value,M.cyclotomic,M.onto,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,M.det det,M.cyc cyc,width,?_⟩
  exact cmp M.Q M.π M.onto (M.degree.trans size) (M.continuous lc hx)
    (fun u h => M.unramified u (support u h).1 (support u h).2)
    (M.plane.Width M.character) (fun _ => Iff.rfl)

end Process
end Selmer.Line

#print axioms Selmer.Line.Record.degree
#print axioms Selmer.Line.Record.continuous
#print axioms Selmer.Line.Record.unramified
#print axioms Selmer.Line.Process.realize
