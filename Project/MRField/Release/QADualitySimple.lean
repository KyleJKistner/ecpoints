import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Splitting off one irreducible summand

Take a smallest nonzero stable subspace in the range. A global
equivariant projection onto that subspace is precomposed with the
old projector, so the new pieces are orthogonal to all earlier pieces.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace QADuality.Constituents
open OAI.NumberTheory.Transcendence.Groups Module
open scoped Classical
variable {k G V : Type} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}

structure Simple (ρ : Representation k G V) (P : Submodule k V) : Prop where
  stable : RepStable ρ P
  nonzero : P ≠ ⊥
  minimal : ∀ Q ≤ P, RepStable ρ Q → Q ≠ ⊥ → Q = P

structure Idem (ρ : Representation k G V) (E : Module.End k V) : Prop where
  square : E * E = E
  equiv : ∀ g, Commute E (ρ g)

structure Inside (E P : Module.End k V) : Prop where
  left : E * P = P
  right : P * E = P

variable {E P Q : Module.End k V}

theorem Inside.trans (h : Inside E P) (t : Inside P Q) : Inside E Q where
  left := calc
    E * Q = E * (P * Q) := congrArg _ t.left.symm
    _ = Q := by rw [← mul_assoc,h.left,t.left]
  right := calc
    Q * E = Q * P * E := congrArg (· * E) t.right.symm
    _ = Q := by rw [mul_assoc,h.right,t.right]

theorem Inside.sub (h : Idem ρ E) (t : Inside E P) : Inside E (E-P) :=
  ⟨by rw [mul_sub,h.square,t.left],by rw [sub_mul,h.square,t.right]⟩

theorem Idem.sub (h : Idem ρ E) (g : Idem ρ P) (t : Inside E P) : Idem ρ (E-P) where
  square := by rw [sub_mul,mul_sub,mul_sub,h.square,t.left,t.right,g.square,sub_self,sub_zero]
  equiv i := (h.equiv i).sub_left (g.equiv i)

theorem Idem.fixed (h : Idem ρ E) {x : V} (hx : x ∈ LinearMap.range E) : E x = x := by
  obtain ⟨v,rfl⟩ := hx
  exact DFunLike.congr_fun h.square v

theorem Idem.stable (h : Idem ρ E) : RepStable ρ (LinearMap.range E) := by
  rintro g _ ⟨v,rfl⟩
  exact ⟨ρ g v,DFunLike.congr_fun (h.equiv g).eq v⟩

theorem Inside.le (t : Inside E P) : LinearMap.range P ≤ LinearMap.range E := by
  rintro _ ⟨v,rfl⟩
  exact ⟨P v,DFunLike.congr_fun t.left v⟩

theorem sub_lt (h : Idem ρ E) (g : Idem ρ P) (t : Inside E P)
    (nz : LinearMap.range P ≠ ⊥) : LinearMap.range (E-P) < LinearMap.range E := by
  refine lt_of_le_not_ge (t.sub h).le ?_
  intro le
  apply nz
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro v
  have eq := (h.sub g t).fixed (le (t.le (LinearMap.mem_range_self P v)))
  rw [LinearMap.sub_apply,h.fixed (t.le (LinearMap.mem_range_self P v)),
    g.fixed (LinearMap.mem_range_self P v),sub_self] at eq
  exact eq.symm

variable [FiniteDimensional k V]

theorem minimal {W : Submodule k V} (st : RepStable ρ W) (nz : W ≠ ⊥) :
    ∃ U ≤ W, Simple ρ U := by
  let S (n : ℕ) := ∃ U ≤ W, RepStable ρ U ∧ U ≠ ⊥ ∧ finrank k U = n
  have ex : ∃ n, S n := ⟨_,W,le_rfl,st,nz,rfl⟩
  obtain ⟨U,hu,su,nu,dim⟩ := Nat.find_spec ex
  refine ⟨U,hu,su,nu,?_⟩
  intro Q hq sq nq
  apply hq.eq_of_not_lt
  intro lt
  have le := Nat.find_min' ex (m := finrank k Q) ⟨Q,hq.trans hu,sq,nq,rfl⟩
  exact (Submodule.finrank_lt_finrank_of_lt lt).not_ge (dim.le.trans le)

theorem split (ss : ρ.IsSemisimpleRepresentation) (h : Idem ρ E) (nz : E ≠ 0) :
    ∃ P : Module.End k V, Idem ρ P ∧ Inside E P ∧ Simple ρ (LinearMap.range P) := by
  obtain ⟨W,le,sm⟩ := minimal h.stable (mt LinearMap.range_eq_bot.mp nz)
  obtain ⟨F,hF,eq⟩ := sm.stable.exists_proj ss
  have im (v : V) : (F*E) v ∈ W := hF.1 _
  have fixed (v : V) (hv : v ∈ W) : (F*E) v = v := by
    change F (E v) = v
    rw [h.fixed (le hv)]
    exact hF.2 v hv
  have range : LinearMap.range (F*E) = W :=
    le_antisymm (by rintro _ ⟨v,rfl⟩; exact im v) (fun v hv => ⟨v,fixed v hv⟩)
  refine ⟨F*E,⟨LinearMap.ext fun v => fixed _ (im v),?_⟩,
    ⟨LinearMap.ext fun v => h.fixed (le (im v)),by rw [mul_assoc,h.square]⟩,range.symm ▸ sm⟩
  intro g
  exact Commute.mul_left (show Commute F (ρ g) from LinearMap.ext (eq g)) (h.equiv g)

end QADuality.Constituents
#print axioms QADuality.Constituents.minimal
#print axioms QADuality.Constituents.sub_lt
#print axioms QADuality.Constituents.split
