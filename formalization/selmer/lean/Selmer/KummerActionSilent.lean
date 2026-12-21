import Selmer.KummerActionOld

/-!
# Local acyclicity in degree one at old silent primes

Inertia need only act trivially modulo a nilpotent ideal. In particular
it may act through the old twists. A cocycle vanishing at Frobenius
becomes additive on inertia one layer at a time. All such additive
characters are conjugation invariant by Kummer proportionality, while
Frobenius minus one is invertible on the coefficients. Thus the cocycle
vanishes. No unramifiedness of x or of its primitive b is required.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary Frobenius OldPrimes

variable {k F R W Γ S : Type*} [Field k] [Field F] [CommRing R] [Group Γ]
  [AddCommGroup W] [Module R W] {D : Roots k F} {L : Γ →* (F →+* F)}
  {A : Sites Γ S} {v : S} {q : ℕ} {C : Site D L A v q}

namespace Valuation
variable (V : Valuation C) (X : Radical D q) [Finite (A.inertia v)]
  (faithful : Function.Injective (restriction L A v)) (ι : k →+* R)

include V X faithful ι in
/-- Every additive inertia character with values in any R-module
is invariant under conjugation in the decomposition group. -/
theorem conjugate (z : A.inertia v → W) (hz : ∀ a b, z (a*b) = z a + z b)
    (a b : A.inertia v) (g : A.D v) (h : (b : A.D v) * g = g * (a : A.D v)) :
    z b = z a := by
  letI := Module.compHom W ι
  let B := Basis.ofVectorSpace k W
  apply B.ext_elem_iff.mpr
  intro i
  obtain ⟨m,hm⟩ := V.proportional X faithful (fun x => B.coord i (z x))
    (fun x y => by simp only [hz,map_add])
  have e := congrArg (fun s => X.exponent L (A.loc v s)) h
  change X.exponent L (A.loc v (b * g)) = X.exponent L (A.loc v (g * a)) at e
  rw [C.exponent_add,C.exponent_add,add_comm (X.exponent L (A.loc v g))] at e
  rw [← B.coord_apply,← B.coord_apply,hm,hm,add_right_cancel e]

private theorem lift (J : Ideal R) (M : Module.End R W)
    (residual : ∀ w, M w - w ∈ J • (⊤ : Submodule R W)) (n : ℕ)
    (w : W) (hw : w ∈ J^n • (⊤ : Submodule R W)) :
    M w - w ∈ J^(n+1) • (⊤ : Submodule R W) := by
  rw [pow_succ,Submodule.mul_smul]
  refine Submodule.smul_induction_on (p := fun y =>
    M y - y ∈ J^n • J • (⊤ : Submodule R W)) hw ?_ ?_
  · intro r hr x _
    rw [map_smul,← smul_sub]
    exact Submodule.smul_mem_smul hr (residual x)
  · intro x y hx hy
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy

private theorem reflect (J : Ideal R) (M : Module.End R W)
    (silent : Function.Bijective (fun w => M w - w))
    (w : W) (hw : M w - w ∈ J • (⊤ : Submodule R W)) :
    w ∈ J • (⊤ : Submodule R W) := by
  let E := LinearEquiv.ofBijective (M - 1 : Module.End R W) silent
  have e : E w ∈ J • (⊤ : Submodule R W) := hw
  rw [← E.symm_apply_apply w]
  refine Submodule.smul_induction_on (p := fun y =>
    E.symm y ∈ J • (⊤ : Submodule R W)) e ?_ ?_
  · intro r hr x _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

include V X faithful ι in
/-- A local crossed homomorphism vanishing on Frobenius is zero.
The hypotheses do not require W to be finite or free. -/
theorem cocycle_zero (normal : (A.inertia v).Normal)
    (M : A.D v → Module.End R W) (d : A.D v → W)
    (hd : ∀ g h, d (g*h) = d g + M g (d h)) (fr : d (A.fr v) = 0)
    (silent : Function.Bijective (fun w => M (A.fr v) w - w))
    {J : Ideal R} {N : ℕ} (nil : J^N = 0)
    (residual : ∀ a ∈ A.inertia v, ∀ w, M a w - w ∈ J • (⊤ : Submodule R W))
    (g : A.D v) : d g = 0 := by
  have step (n : ℕ) (a : A.inertia v) : d a ∈ J^n • (⊤ : Submodule R W) := by
    induction n generalizing a with
    | zero => rw [pow_zero,Submodule.one_smul]; exact Submodule.mem_top
    | succ n ih =>
      let P := J^(n+1) • (⊤ : Submodule R W)
      let z : A.inertia v → W ⧸ P := fun s => P.mkQ (d s)
      have hz (b c : A.inertia v) : z (b*c) = z b + z c := by
        simp only [z,Subgroup.coe_mul,hd,map_add]
        exact congrArg _ ((Submodule.Quotient.eq P).mpr
          (lift J (M b) (residual _ b.property) n (d c) (ih c)))
      let b : A.inertia v := ⟨A.fr v * a * (A.fr v)⁻¹,normal.conj_mem _ a.property _⟩
      have eq : (b : A.D v) * A.fr v = A.fr v * a := inv_mul_cancel_right _ _
      have he := congrArg d eq
      rw [hd b (A.fr v),hd (A.fr v) a,fr,map_zero,add_zero,zero_add] at he
      have fixed := V.conjugate X faithful ι z hz a b _ eq
      change P.mkQ (d b) = P.mkQ (d a) at fixed
      rw [he] at fixed
      exact reflect _ _ silent _ ((Submodule.Quotient.eq P).mp fixed)
  obtain ⟨n,a,ha,rfl⟩ := C.gen g
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    have h := step N ⟨a,ha⟩
    rw [nil] at h
    change d a ∈ (⊥ : Ideal R) • (⊤ : Submodule R W) at h
    rw [Submodule.bot_smul,Submodule.mem_bot] at h
    exact h
  | succ n ih => rw [pow_succ',mul_assoc,hd,ih,fr,map_zero,add_zero]


variable [StarRing R] {ι' : Type*} {f : Translation.Form R W}
  (c : Cochain f Γ ι')

include V X faithful ι in
/-- The unique primitive at Frobenius is a primitive on the full
decomposition group, including any inertia acting by old twists. -/
theorem primitive (normal : (A.inertia v).Normal) (silent : c.Silent (A.σ v))
    {J : Ideal R} {N : ℕ} (nil : J^N = 0)
    (residual : ∀ a ∈ A.inertia v, ∀ w,
      c.L (A.loc v a) w - w ∈ J • (⊤ : Submodule R W))
    (g : A.D v) : c.Primitive (A.loc v g) (c.primitive (A.σ v)) := by
  intro i
  let u := c.primitive (A.σ v) i
  let M := fun a : A.D v => c.L (A.loc v a)
  let d := fun a : A.D v => c.x (A.loc v a) i - (M a u - u)
  have hd (a b : A.D v) : d (a*b) = d a + M a (d b) := by
    simp only [d,M,map_mul,c.x_mul,Module.End.mul_apply,map_sub]
    abel
  have hfr : d (A.fr v) = 0 := sub_eq_zero.mpr (c.primitive_spec silent i)
  exact sub_eq_zero.mp (V.cocycle_zero X faithful ι normal M d hd hfr silent.2 nil residual g)

end Valuation

namespace Family
variable {old : Finset S} (P : Family D L A old) (ι : k →+* R) [StarRing R]
  {ι' : Type*} {f : Translation.Form R W} (c : Cochain f Γ ι')
  (eqχ : c.χ = D.cyclo L ι) (normal : ∀ v : old, (A.inertia v).Normal)

include P eqχ normal in
theorem old_data_of_silence {J : Ideal R} {N : ℕ} (nil : J^N = 0)
    (residual : ∀ v : old, ∀ a ∈ A.inertia v, ∀ w,
      c.L (A.loc v a) w - w ∈ J • (⊤ : Submodule R W))
    (silent : ∀ v : old, c.Silent (A.σ v)) :
    OldData A old c (fun v => c.primitive (A.σ v)) := by
  apply P.old_data ι c eqχ
  intro v g
  letI := P.finite v
  exact (P.value v).primitive (P.radical v) (P.faithful v) ι c
    (normal v) (silent v) nil (residual v) g

include P eqχ normal in
/-- It suffices to check triviality of inertia and absence of
Frobenius-fixed vectors on the residue module. -/
theorem old_data_of_residue [Finite W] {U : Type*} [AddCommGroup U]
    {J : Ideal R} {N : ℕ} (nil : J^N = 0) (ρ : W →+ U) (onto : Function.Surjective ρ)
    (ker : ∀ w, ρ w = 0 → w ∈ J • (⊤ : Submodule R W))
    (inert : ∀ v : old, ∀ a ∈ A.inertia v, ∀ w, ρ (c.L (A.loc v a) w) = ρ w)
    (T : old → U →+ U) (action : ∀ v : old, ∀ w, ρ (c.L (A.σ v) w) = T v (ρ w))
    (silent : ∀ v : old, ∀ u, T v u = u → u = 0) :
    OldData A old c (fun v => c.primitive (A.σ v)) := by
  apply P.old_data_of_silence ι c eqχ normal nil
  · intro v a ha w
    exact ker _ (by rw [map_sub,inert v a ha,sub_self])
  · intro v
    apply c.silent_of_residue _ nil ρ onto ker (T v) (action v) (silent v)
    rw [eqχ]
    exact (P.site v).cyclotomic ι (A.fr v)

end Family

end Selmer.KummerAction

#print axioms Selmer.KummerAction.Valuation.conjugate
#print axioms Selmer.KummerAction.Valuation.cocycle_zero
#print axioms Selmer.KummerAction.Valuation.primitive
#print axioms Selmer.KummerAction.Family.old_data_of_silence
#print axioms Selmer.KummerAction.Family.old_data_of_residue
