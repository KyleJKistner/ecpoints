import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Extending linear functionals over finite cyclic coefficient rings

Baer's criterion in the special form used for scalar trace values. We verify
the criterion over ℤ/n by exhibiting a multiplier for every functional on
an ideal. The subsequent extension applies to modules of arbitrary size.
-/

set_option autoImplicit false
open scoped Fin.NatCast
noncomputable section
namespace Selmer.MixedTrace

/-- Every linear functional on an ideal is multiplication by a scalar. -/
def SelfInjective (R : Type*) [CommRing R] : Prop :=
  ∀ (I : Ideal R) (f : I →ₗ[R] R), ∃ y : R, ∀ x : I, f x = x.val * y

variable {n : ℕ}

private theorem cast_zero (hn : 0 < n) (r : ℕ) : (r : ZMod n) = 0 ↔ n ∣ r := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change (r : Fin (n+1)) = 0 ↔ _
    rw [Fin.ext_iff, Fin.val_natCast, Fin.val_zero, Nat.dvd_iff_mod_eq_zero]

private theorem rep (hn : 0 < n) (x : ZMod n) : ∃ r : ℕ, (r : ZMod n) = x := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change Fin (n+1) at x
    refine ⟨x.val, ?_⟩
    change (x.val : Fin (n+1)) = x
    exact Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt x.isLt))

theorem coefficient_unique (hn : 0 < n) {R : Type*} [CommRing R]
    (φ ψ : ZMod n →+* R) : φ = ψ := by
  apply RingHom.ext
  intro x
  obtain ⟨r,rfl⟩ := rep hn x
  rw [map_natCast,map_natCast]

private theorem generator (hn : 0 < n) (I : Ideal (ZMod n)) :
    ∃ d : ℕ, 0 < d ∧ (d : ZMod n) ∈ I ∧ ∀ a : ℕ, (a : ZMod n) ∈ I → d ∣ a := by
  classical
  have nz := (cast_zero hn n).mpr dvd_rfl
  have hex : ∃ a : ℕ, 0 < a ∧ (a : ZMod n) ∈ I := ⟨n, hn, by rw [nz]; exact I.zero_mem⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ (d : ZMod n) ∈ I := Nat.find_spec hex
  refine ⟨d, hd.1, hd.2, fun a ha => ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra h
  refine Nat.find_min hex (Nat.mod_lt a hd.1) ⟨Nat.pos_of_ne_zero h, ?_⟩
  rw [Nat.mod_eq_sub_mul_div, Nat.cast_sub (Nat.mul_div_le _ _), Nat.cast_mul]
  exact I.sub_mem ha (I.mul_mem_right _ hd.2)

/-- For the least positive representative d in an ideal, n = d m.
The image of d is killed by m, hence is again a multiple of d. -/
theorem zmod (hn : 0 < n) : SelfInjective (ZMod n) := by
  intro I f
  obtain ⟨d,_,hd,divides⟩ := generator hn I
  have nz := (cast_zero hn n).mpr dvd_rfl
  obtain ⟨m, hm⟩ := divides n (by rw [nz]; exact I.zero_mem)
  have pos : 0 < m := Nat.pos_of_ne_zero fun e => by simp [hm, e] at hn
  let x : I := ⟨d, hd⟩
  have killed : (m : ZMod n) • x = 0 := by
    apply Subtype.ext
    change (m : ZMod n) * d = 0
    rw [mul_comm, ← Nat.cast_mul, ← hm, nz]
  obtain ⟨r, hr⟩ := rep hn (f x)
  have div : m * d ∣ m * r := by
    rw [mul_comm m d, ← hm, ← cast_zero hn, Nat.cast_mul, hr, ← smul_eq_mul,
      ← map_smul, killed, map_zero]
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left pos div
  refine ⟨t, fun y => ?_⟩
  obtain ⟨a, ha⟩ := rep hn y.val
  obtain ⟨b, hb⟩ := divides a (ha.symm ▸ y.property)
  have e : y = (b : ZMod n) • x := by
    apply Subtype.ext
    change y.val = (b : ZMod n) * d
    rw [← ha, hb, Nat.cast_mul, mul_comm]
  rw [e, map_smul, ← hr, ht, Nat.cast_mul]
  exact (mul_assoc _ _ _).symm

private theorem ann (hn : 0 < n) (I : Ideal (ZMod n)) (h : (1 : ZMod n) ∉ I) :
    ∃ y : ZMod n, y ≠ 0 ∧ ∀ r ∈ I, r * y = 0 := by
  obtain ⟨d,hd,mem,divides⟩ := generator hn I
  have nz := (cast_zero hn n).mpr dvd_rfl
  obtain ⟨m, hm⟩ := divides n (by rw [nz]; exact I.zero_mem)
  have pos : 0 < m := Nat.pos_of_ne_zero fun e => by simp [hm, e] at hn
  have lt : 1 < d := lt_of_le_of_ne hd (fun e => h (by simpa [← e] using mem))
  refine ⟨m, fun e => ?_, fun r hr => ?_⟩
  · have l := Nat.le_of_dvd pos ((cast_zero hn m).mp e)
    have a : m < d * m := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right lt pos
    exact Nat.not_le_of_lt a (hm ▸ l)
  · obtain ⟨a, rfl⟩ := rep hn r
    obtain ⟨b,rfl⟩ := divides a hr
    rw [← Nat.cast_mul,mul_right_comm,← hm,Nat.cast_mul,nz,zero_mul]

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

/-- Adjoin one element to the domain of a partial functional. -/
private theorem adjoin (h : SelfInjective R) (f : X →ₗ.[R] R) (x : X) :
    ∃ g : X →ₗ.[R] R, f ≤ g ∧ x ∈ g.domain := by
  let l := LinearMap.toSpanSingleton R X x
  let I : Ideal R := f.domain.comap l
  let a : I →ₗ[R] f.domain := l.restrict (fun _ h => h)
  obtain ⟨y, hy⟩ := h I (f.toFun.comp a)
  have eq (r : R) (hr : r • x ∈ f.domain) : f ⟨r • x, hr⟩ = r • y := hy ⟨r,hr⟩
  have zero (r : R) (hr : r • x = 0) : r • y = 0 := by
    rw [← eq r (hr.symm ▸ f.domain.zero_mem)]
    exact (congrArg f (Subtype.ext hr : (⟨_, _⟩ : f.domain) = 0)).trans f.map_zero
  let t : X →ₗ.[R] R := LinearPMap.mkSpanSingleton' x y zero
  have agree (u : f.domain) (v : t.domain) (e : u.val = v.val) : f u = t v := by
    obtain ⟨v,hv⟩ := v
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    change u.val = r • x at e
    have hr : r • x ∈ f.domain := e ▸ u.property
    rw [show u = ⟨r • x, hr⟩ from Subtype.ext e, eq]
    exact (LinearPMap.mkSpanSingleton'_apply (σ := RingHom.id R) x y zero r _).symm
  exact ⟨f.sup t agree, f.left_le_sup t agree,
    (f.right_le_sup t agree).1 (Submodule.mem_span_singleton_self x)⟩

theorem SelfInjective.extend (h : SelfInjective R) {U : Submodule R X} (p : U →ₗ[R] R) :
    ∃ t : X →ₗ[R] R, t.comp U.subtype = p := by
  let f : X →ₗ.[R] R := ⟨U,p⟩
  obtain ⟨g,le,maximal⟩ := zorn_le_nonempty₀ Set.univ (fun c _ hc _ _ =>
    ⟨LinearPMap.sSup c hc.directedOn, Set.mem_univ _, fun _ hu =>
      LinearPMap.le_sSup hc.directedOn hu⟩) f (Set.mem_univ f)
  have all (x : X) : x ∈ g.domain := by
    obtain ⟨k,hk,hx⟩ := adjoin h g x
    exact (maximal.eq_of_ge (Set.mem_univ _) hk) ▸ hx
  let i := (LinearMap.id : X →ₗ[R] X).codRestrict g.domain all
  refine ⟨g.toFun.comp i, LinearMap.ext fun x => ?_⟩
  exact (le.2 (x := x) (y := i x.val) rfl).symm

/-- A relation on the kernel suffices for factorization on the full target. -/
theorem SelfInjective.factor (h : SelfInjective R) (d : X →ₗ[R] Y) (p : X →ₗ[R] R)
    (hp : ∀ x, d x = 0 → p x = 0) : ∃ t : Y →ₗ[R] R, ∀ x, t (d x) = p x := by
  let q := (LinearMap.ker d).liftQ p (fun x hx => hp x hx)
  obtain ⟨t,ht⟩ := h.extend (q.comp d.quotKerEquivRange.symm.toLinearMap)
  refine ⟨t, fun x => ?_⟩
  have e := LinearMap.congr_fun ht (d.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Submodule.subtype_apply, LinearMap.quotKerEquivRange_apply_mk, q,
    Submodule.liftQ_apply] using! e

/-- Linear readings with values in the coefficient ring distinguish elements. -/
def Separates (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X] : Prop :=
  ∀ x y : X, (∀ u : X →ₗ[R] R, u x = u y) → x = y

/-- Even a nonfree module over ℤ/n has enough ℤ/n-valued linear forms. -/
theorem zmod_separates (hn : 0 < n) (V : Type*) [AddCommGroup V] [Module (ZMod n) V] :
    Separates (ZMod n) V := by
  intro x y eq
  by_contra h
  let l := LinearMap.toSpanSingleton (ZMod n) V (x-y)
  have one : (1 : ZMod n) ∉ LinearMap.ker l := by
    change ¬ (1 : ZMod n) • (x-y) = 0
    rw [one_smul, sub_eq_zero]
    exact h
  obtain ⟨r,hr,kill⟩ := ann hn (LinearMap.ker l) one
  obtain ⟨t,ht⟩ := (zmod hn).factor l (LinearMap.toSpanSingleton _ _ r) kill
  have e : t ((1 : ZMod n) • (x-y)) = (1 : ZMod n) • r := ht 1
  rw [one_smul, one_smul, map_sub, eq t, sub_self] at e
  exact hr e.symm

end Selmer.MixedTrace

#print axioms Selmer.MixedTrace.zmod
#print axioms Selmer.MixedTrace.SelfInjective.extend
#print axioms Selmer.MixedTrace.SelfInjective.factor
#print axioms Selmer.MixedTrace.zmod_separates
