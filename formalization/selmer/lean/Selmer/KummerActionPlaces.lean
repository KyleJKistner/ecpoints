import Selmer.KummerActionDescent
import Selmer.KummerActionSilent

/-!
# Field input for simultaneous old normalization and the two new marks

Only the old primes require radicals. At a new mark, a local
eigenvector and its Frobenius transform have the same value. Reduction
of their quotient suffices to prove that every additive inertia
character is invariant under conjugation. Thus a cocycle with unramified
coefficients is itself unramified by silence. The old primitive of the
cups still has to be unramified at the new marks.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary Frobenius OldPrimes

variable {k F R W Γ S : Type*} [Field k] [Field F] [CommRing R] [Group Γ]
  [AddCommGroup W] [Module R W] {D : Roots k F} {L : Γ →* (F →+* F)}
  {A : Sites Γ S} {v : S} {q : ℕ} {C : Site D L A v q}

namespace LocalValue
variable (V : LocalValue C) (H : Integral C) [Finite (A.inertia v)]
  (faithful : Function.Injective (restriction L A v))

include V H faithful in
/-- No radical of the uniformizer is needed for conjugation invariance. -/
theorem conjugate (z : A.inertia v → k) (hz : ∀ a b, z (a*b) = z a + z b)
    (a b : A.inertia v) (g : A.D v) (h : (b : A.D v) * g = g * (a : A.D v)) :
    z b = z a := by
  have fix (s : A.D v) (y : k) : L (A.loc v s) (D.ζ y) = D.ζ y := by
    rw [← D.action,C.trivial,one_mul]
  obtain ⟨x,hx,he⟩ := eigen D (restriction L A v) faithful (fun s => fix s) z hz
  have eig (s : A.inertia v) : L (A.loc v s) x = D.ζ (z s) * x := he s
  have hnx := (map_ne_zero (L (A.loc v g))).mpr hx
  have hv : V.ord (L (A.loc v g) x / x) = 0 := by
    rw [V.div _ _ hnx hx,V.preserves H _ x hx,sub_self]
  obtain ⟨u,hu,hn⟩ := (V.unit _ (div_ne_zero hnx hx)).mp hv
  have e : L (A.loc v b) (u : F) = ((C.J.zeta (z a - z b) * u : C.J.B) : F) := by
    rw [Subring.coe_mul,C.J.zeta_val,hu,map_div₀,← Roots.comp_apply,← map_mul,h,map_mul,
      Roots.comp_apply,eig a,eig b,map_mul,fix,mul_div_mul_comm]
    have r : D.ζ (z a - z b) = D.ζ (z a) / D.ζ (z b) := by
      apply (eq_div_iff (D.nonzero _)).mpr
      rw [← D.add,sub_add_cancel]
    rw [r]
  have er := C.inertia b b.property _ _ e
  rw [map_mul] at er
  symm
  apply sub_eq_zero.mp
  apply C.J.redζ_injective
  rw [C.J.redζ_zero]
  exact mul_right_cancel₀ hn (er.trans (one_mul _).symm)

variable (ι : k →+* R) [StarRing R] {ι' : Type*} {f : Translation.Form R W}
  (c : Cochain f Γ ι')

include V H faithful ι in
theorem inert_x (silent : c.Silent (A.σ v))
    (inert : ∀ a ∈ A.inertia v, c.L (A.loc v a) = 1)
    (a : A.D v) (ha : a ∈ A.inertia v) : c.x (A.loc v a) = 0 := by
  letI := Module.compHom W ι
  let B := Basis.ofVectorSpace k W
  let g := A.fr v
  let b : A.inertia v := ⟨g * a * g⁻¹,H.normal.conj_mem a ha g⟩
  have eq : (b : A.D v) * g = g * a := inv_mul_cancel_right _ _
  funext i
  have same : c.x (A.loc v b) i = c.x (A.loc v a) i := by
    apply B.ext_elem_iff.mpr
    intro j
    let z : A.inertia v → k := fun s => B.coord j (c.x (A.loc v s) i)
    have hz (s t : A.inertia v) : z (s*t) = z s + z t := by
      simp only [z,Subgroup.coe_mul,map_mul,c.x_mul,inert s s.property,
        Module.End.one_apply,map_add]
    exact V.conjugate H faithful z hz ⟨a,ha⟩ b g eq
  have h := congrArg (fun s => c.x (A.loc v s) i) eq
  change c.x (A.loc v (b * g)) i = c.x (A.loc v (g * a)) i at h
  rw [map_mul (A.loc v) (b : A.D v) g,map_mul (A.loc v) g a,
      c.x_mul (A.loc v b) (A.loc v g),c.x_mul (A.loc v g) (A.loc v a),inert b b.property,Module.End.one_apply,same,
    add_comm (c.x (A.loc v a) i)] at h
  apply silent.2.1
  change c.L (A.loc v g) (c.x (A.loc v a) i) - c.x (A.loc v a) i = c.L (A.loc v g) 0 - 0
  rw [map_zero,sub_self,sub_eq_zero]
  exact (add_left_cancel h).symm

end LocalValue

abbrev marked (A : Sites Γ S) (v : S) := v = A.q₀ ∨ v = A.q₁

abbrev relevant (A : Sites Γ S) (old : Finset S) (v : S) := v ∈ old ∨ marked A v

/-- Arithmetic data on the original finite decomposition images.
Fixed auxiliary places outside the old primes and marks need no charts.
The prime function may be extended there arbitrarily. -/
structure Places (D : Roots k F) (L : Γ →* (F →+* F)) (A : Sites Γ S) (old : Finset S) where
  prime : S → ℕ
  apart : ∀ v : old, v.val ≠ A.q₀ ∧ v.val ≠ A.q₁
  distinct : ∀ v : old, ∀ w, relevant A old w → v.val ≠ w → (prime v).Coprime (prime w)
  site : ∀ v, relevant A old v → Site D L A v (prime v)
  integral : ∀ v h, Integral (site v h)
  value : ∀ v h, LocalValue (site v h)
  finite : ∀ v, relevant A old v → Finite (A.D v)
  faithful : ∀ v, relevant A old v → Function.Injective (restriction L A v)
  radical : ∀ v : old, Radical D (prime v)

variable {old : Finset S}

namespace Places
variable (B : Places D L A old)

def family : Family D L A old where
  apart := B.apart
  prime v := B.prime v
  distinct v w h := B.distinct v w (Or.inl w.property) (fun e => h (Subtype.ext e))
  site v := B.site v (Or.inl v.property)
  radical := B.radical
  value v := by
    letI := B.finite v (Or.inl v.property)
    exact (B.value v _).valuation (B.integral v _)
  finite v := by
    letI := B.finite v (Or.inl v.property)
    infer_instance
  faithful v := B.faithful v (Or.inl v.property)

end Places

variable [StarRing R] {ι' U : Type*} [AddCommGroup U] {f : Translation.Form R W}

/-- Conditions on the original cochain and coefficient action.
There is no condition at all on x and there is no condition on b
at the old primes. -/
structure Residual (A : Sites Γ S) (old : Finset S) (c : Cochain f Γ ι')
    (U : Type*) [AddCommGroup U] where
  J : Ideal R
  N : ℕ
  nil : J^N = 0
  ρ : W →+ U
  onto : Function.Surjective ρ
  ker : ∀ w, ρ w = 0 → w ∈ J • (⊤ : Submodule R W)
  T : S → U →+ U
  action : ∀ v, relevant A old v → ∀ w, ρ (c.L (A.σ v) w) = T v (ρ w)
  silent : ∀ v, relevant A old v → ∀ u, T v u = u → u = 0
  old_inertia : ∀ v : old, ∀ a ∈ A.inertia v, ∀ w, ρ (c.L (A.loc v a) w) = ρ w
  new_inertia : ∀ v, marked A v → ∀ a ∈ A.inertia v, c.L (A.loc v a) = 1 ∧ c.b (A.loc v a) = 0

namespace Places
variable (B : Places D L A old) (ι : k →+* R) (c : Cochain f Γ ι')
  (eqχ : c.χ = D.cyclo L ι) (r : Residual A old c U) [Finite W]

include B eqχ r in
theorem silent (v : S) (h : relevant A old v) : c.Silent (A.σ v) := by
  apply c.silent_of_residue _ r.nil r.ρ r.onto r.ker (r.T v) (r.action v h) (r.silent v h)
  rw [eqχ]
  exact (B.site v h).cyclotomic ι (A.fr v)

include B eqχ r in
theorem old_data : OldData A old c (fun s => c.primitive (A.σ s)) :=
  B.family.old_data_of_residue ι c eqχ
    (fun s => (B.integral s (Or.inl s.property)).normal)
    r.nil r.ρ r.onto r.ker r.old_inertia (fun s => r.T s)
    (fun s => r.action s (Or.inl s.property)) (fun s => r.silent s (Or.inl s.property))

include r in
theorem marks (v : S) (hv : marked A v) :
    c.Silent (A.σ v) ∧ (B.family.kummer ι eqχ).unramified c v := by
  have h : relevant A old v := Or.inr hv
  letI := B.finite v h
  have hs := B.silent ι c eqχ r v h
  refine ⟨hs,B.family.unramified ι c eqχ (B.site v h) ?_ ?_⟩
  · intro w
    apply B.distinct w v h
    intro e
    exact hv.elim (fun h₀ => (B.apart w).1 (e.trans h₀)) (fun h₁ => (B.apart w).2 (e.trans h₁))
  · intro a ha
    obtain ⟨haL,hb⟩ := r.new_inertia v hv a ha
    exact ⟨haL,(B.value v h).inert_x (B.integral v h) (B.faithful v h) ι c hs
      (fun b hb => (r.new_inertia v hv b hb).1) a ha,hb⟩

end Places
end Selmer.KummerAction

#print axioms Selmer.KummerAction.LocalValue.conjugate
#print axioms Selmer.KummerAction.LocalValue.inert_x
#print axioms Selmer.KummerAction.Places.family
#print axioms Selmer.KummerAction.Places.old_data
#print axioms Selmer.KummerAction.Places.marks
