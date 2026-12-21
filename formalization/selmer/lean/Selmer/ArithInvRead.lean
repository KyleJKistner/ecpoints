import Selmer.ArithInvPrecision

/-!
# Additive naturality and extension of linear homotopies

Reading a mixed trace by any additive map between two finite coefficient
rings receiving ℤ/n commutes with evaluating that trace. This permits
comparison through a common smaller precision without flatness.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Boundary TraceExtension MixedTrace ScalarRealization.Compact

variable {n : ℕ} {R E X : Type*} [CommRing R] [CommRing E]

private theorem repr (hn : 0 < n) (z : ZMod n) : ∃ m : ℕ, (m : ZMod n) = z := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change Fin (n+1) at z
    exact ⟨z.val,Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt z.isLt))⟩

theorem additive_mul (hn : 0 < n) (φ : ZMod n →+* R) (ψ : ZMod n →+* E)
    (u : R →+ E) (r : ZMod n) (x : R) :
    u (φ r * x) = ψ r * u x := by
  obtain ⟨a,rfl⟩ := repr hn r
  rw [map_natCast,map_natCast,← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul]

variable {Γ S : Type*} [Group Γ] {A : Sites Γ S} {ω : Γ →* ZMod n}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}

theorem read_add [Fintype S] [Finite R] [Finite E] (T : MixedTrace.Data A ω N O)
    (hn : 0 < n) (φ : ZMod n →+* R) (ψ : ZMod n →+* E)
    (u : R →+ E) (z : A.Top R) :
    u (T.trace hn φ z) = T.trace hn ψ (change A u z) := by
  letI := φ.toAlgebra
  letI := ψ.toAlgebra
  let f : R →ₗ[ZMod n] E := {
    toAddHom := u.toAddHom
    map_smul' := fun r x => additive_mul hn φ ψ u r x }
  apply zmod_separates hn E
  intro v
  exact (T.read (zmod hn) R (zmod_separates hn R) (v.comp f) z).trans
    (T.read (zmod hn) E (zmod_separates hn E) v (change A u z)).symm

theorem read_continuous (u : R →+ E) {z : A.Top R} (hz : z ∈ C A R N O) :
    change A u z ∈ C A E N O :=
  ⟨lc₃_map u hz.1,fun v => lc₂_map u (hz.2 v)⟩

theorem outgoing_add (hn : 0 < n) (φ : ZMod n →+* R) (ψ : ZMod n →+* E)
    (u : R →+ E) (z : A.Top R) :
    outgoing A (ψ.toMonoidHom.comp ω) (change A u z) =
      fun x => u (outgoing A (φ.toMonoidHom.comp ω) z x) := by
  have eq (r : ZMod n) (b : R) : u (φ.toMonoidHom r * b) = ψ.toMonoidHom r * u b :=
    additive_mul hn φ ψ u _ _
  funext x
  rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp only [outgoing,Sum.elim_inl,Sum.elim_inr,d₃,d₂,LinearMap.coe_mk,AddHom.coe_mk,
      MonoidHom.comp_apply,change,map_add,map_sub,eq]

theorem closed_add (hn : 0 < n) (φ : ZMod n →+* R) (ψ : ZMod n →+* E)
    (u : R →+ E) {z : A.Top R} (hz : z ∈ Z A (φ.toMonoidHom.comp ω) N O) :
    change A u z ∈ Z A (ψ.toMonoidHom.comp ω) N O := by
  obtain ⟨h,e⟩ := (closed_iff _ _).mp hz
  refine (closed_iff _ _).mpr ⟨read_continuous u h,?_⟩
  rw [outgoing_add hn φ ψ u,e]
  exact funext fun _ => map_zero u

section Functional
variable [Finite E] [Algebra R E] (sep : Separates R E) (f : (X → R) →ₗ[R] R)

private def extendValue (z : X → E) : E := by
  classical
  letI := Fintype.ofFinite E
  exact ∑ a : E, f (fun x => if z x = a then 1 else 0) • a

private theorem extendRead (u : E →ₗ[R] R) (z : X → E) :
    u (extendValue f z) = f (fun x => u (z x)) := by
  classical
  letI := Fintype.ofFinite E
  have eq (v : X → R) (a : E) : u (f v • a) = f (u a • v) := by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [extendValue,map_sum]
  simp_rw [eq]
  rw [← map_sum]
  apply congrArg f
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single (z x)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

include sep in
theorem extend_functional :
    ∃ g : (X → E) →ₗ[E] E, ∀ (u : E →ₗ[R] R) (x : X → E),
      u (g x) = f (fun i => u (x i)) := by
  refine ⟨{ toFun := extendValue f, map_add' := ?_, map_smul' := ?_ },extendRead f⟩
  · intro a b
    apply sep
    intro u
    rw [map_add,extendRead,extendRead,extendRead,← map_add]
    exact congrArg f (funext fun _ => map_add u _ _)
  · intro b a
    apply sep
    intro u
    rw [extendRead]
    exact (extendRead f (u.comp (LinearMap.mulLeft R b)) a).symm
end Functional

end Selmer.ArithInv
#print axioms Selmer.ArithInv.read_add
#print axioms Selmer.ArithInv.closed_add
#print axioms Selmer.ArithInv.extend_functional
