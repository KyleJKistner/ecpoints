import MRField.Release.QADualityTranspose
import Mathlib.GroupTheory.OrderOfElement

/-!
# Realizing a pair of operators inside two copies of a common matrix action

The embeddings can differ. In the application the second embedding uses
inversion on cyclic indices, so the parameter is self-adjoint.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
namespace QADuality.Copies
variable {B : Type*} {V : Type*} {I : Type} [Ring B] [AddCommGroup V]
  [Fintype I] [DecidableEq I] [Module ℝ V]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  (a : B →+* AddMonoid.End V) (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (α : Matrix I I B →+* AddMonoid.End N) (d e : M →+ N)

def Models (F : Matrix I I B) (u : AddMonoid.End M) : Prop := ∀ x, α F (d x) = d (u x)

def Witness (u v : AddMonoid.End M) : Prop :=
  ∃ F G, Adj a P F G ∧ Models α d F u ∧ Models α e G v

variable {a P α d e} {u v y z : AddMonoid.End M} {F G : Matrix I I B}

theorem Models.add (h : Models α d F u) (k : Models α d G v) :
    Models α d (F+G) (u+v) := by
  intro x
  rw [map_add]
  change α F (d x) + α G (d x) = d (u x + v x)
  rw [h,k,map_add]

theorem Models.neg (h : Models α d F u) : Models α d (-F) (-u) := by
  intro x
  rw [map_neg]
  change -α F (d x) = d (-u x)
  rw [h,map_neg]

theorem Models.mul (h : Models α d F u) (k : Models α d G v) :
    Models α d (F*G) (u*v) := by
  intro x
  rw [map_mul]
  change α F (α G (d x)) = d (u (v x))
  rw [k,h]

theorem Witness.add (h : Witness a P α d e u v) (k : Witness a P α d e y z) :
    Witness a P α d e (u+y) (v+z) := by
  obtain ⟨F,G,b,c,l⟩ := h
  obtain ⟨U,W,r,s,t⟩ := k
  exact ⟨_,_,b.add r,c.add s,l.add t⟩

theorem Witness.neg (h : Witness a P α d e u v) :
    Witness a P α d e (-u) (-v) := by
  obtain ⟨F,G,b,c,l⟩ := h
  exact ⟨_,_,b.neg,c.neg,l.neg⟩

theorem Witness.mul (h : Witness a P α d e u v) (k : Witness a P α d e y z) :
    Witness a P α d e (u*y) (z*v) := by
  obtain ⟨F,G,b,c,l⟩ := h
  obtain ⟨U,W,r,s,t⟩ := k
  exact ⟨_,_,b.mul r,c.mul s,t.mul l⟩

theorem torsion_of_factor {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End N)
    {f g : R} (h : ∃ (m : ℤ) (w : R), m ≠ 0 ∧ m • f = w * (g*f)) (x : N)
    (t : IsOfFinAddOrder (ρ g (ρ f x))) : IsOfFinAddOrder (ρ f x) := by
  obtain ⟨m,w,hm,hw⟩ := h
  have he : m • ρ f x = ρ w (ρ g (ρ f x)) := by
    change (m • ρ f) x = _
    rw [← map_zsmul,hw,map_mul,map_mul]
    rfl
  obtain ⟨n,hn,en⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp t
  refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n*m,mul_ne_zero hn hm,?_⟩
  rw [mul_smul,he,← map_zsmul,en,map_zero]

theorem Witness.reflect (h : Witness a P α d e u v)
    (factor : ∀ F G : Matrix I I B, Adj a P F G →
      ∃ (m : ℤ) (w : Matrix I I B), m ≠ 0 ∧ m • F = w * (G*F))
    (inj : Function.Injective d) (x y : M) (eq : d (u x) = e y)
    (hy : IsOfFinAddOrder (v y)) : IsOfFinAddOrder (u x) := by
  obtain ⟨F,G,b,c,l⟩ := h
  have k : IsOfFinAddOrder (α G (α F (d x))) := by
    rw [c,eq,l]
    obtain ⟨n,hn,en⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hy
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,hn,by rw [← map_zsmul,en,map_zero]⟩
  have t := torsion_of_factor α (factor F G b) _ k
  rw [c] at t
  obtain ⟨n,hn,en⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp t
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,hn,inj (by rw [map_zsmul,en,map_zero])⟩

end QADuality.Copies
#print axioms QADuality.Copies.Witness.mul
#print axioms QADuality.Copies.Witness.reflect
