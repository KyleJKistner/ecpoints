import Selmer.GeoRational

/-!
# Finite generation from rational points at level one

An explicit lifting argument through a complete coefficient ring promotes
residue generators to integral generators. Separation is proved on integral
cohomology before imposing the Kummer condition.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl

variable {G A R T D : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} {J : G →* Module.End R D}

/-- Sequential completeness for the powers of π, in congruence form. -/
def Complete (π : R) : Prop := ∀ f : ℕ → R, (∀ n, ∃ z, f (n+1) - f n = π ^ n * z) →
    ∃ x, ∀ n : ℕ, ∃ z, x - f n = π ^ n * z

theorem generate {Y I : Type*} [AddCommGroup Y] [Module R Y]
    (complete : Complete π) (sep : ∀ y : Y, (∀ n : ℕ, ∃ v, y = π ^ n • v) → y = 0)
    (f : (I → R) →ₗ[R] Y) (res : ∀ y, ∃ t u, y - f t = π • u) :
    Function.Surjective f := by
  intro y
  choose t u hu using res
  let s : ℕ → (I → R) × Y := Nat.rec (0,y)
    (fun n p => (p.1 + π ^ n • t p.2,u p.2))
  have approx (n : ℕ) : y - f (s n).1 = π ^ n • (s n).2 := by
    induction n with
    | zero =>
      change y - f 0 = π ^ 0 • y
      simp
    | succ n ih =>
      change y - f ((s n).1 + π ^ n • t (s n).2) = π ^ (n+1) • u (s n).2
      rw [map_add,map_smul,← sub_sub,ih,← smul_sub,hu,pow_succ,mul_smul]
  have incr (i : I) (n : ℕ) : ∃ z, (s (n+1)).1 i - (s n).1 i = π ^ n * z := by
    refine ⟨t (s n).2 i,?_⟩
    change (s n).1 i + π ^ n * t (s n).2 i - (s n).1 i = _
    rw [add_sub_cancel_left]
  choose x hx using fun i => complete (fun n => (s n).1 i) (incr i)
  refine ⟨x,Eq.symm (sub_eq_zero.mp (sep (y-f x) ?_))⟩
  intro n
  choose z hz using fun i => hx i n
  have he : x - (s n).1 = π ^ n • z := funext hz
  refine ⟨(s n).2 - f z,?_⟩
  rw [smul_sub,← approx,← map_smul,← he,map_sub]
  abel

namespace Tower.Points

variable {W : Tower π L N M} {E : Embedding J M} {P : W.Points E}
  {m : ℕ} {c : P.subgroup} {a b : rational M}

theorem Links.unique (h : P.Links m c a) (k : P.Links m c b) :
    W.project m a = W.project m b := by
  rw [← sub_eq_zero,← map_sub,(h.sub k).kernel]
  exact ⟨0,by simp⟩

variable (P)

def pointClass (m : ℕ) : P.subgroup →+ W.quotient m :=
  AddMonoidHom.ofMapSub (fun x => W.project m (P.links_exists m x).choose) (fun x y => by
    rw [← map_sub]
    exact (P.links_exists m (x-y)).choose_spec.unique
      ((P.links_exists m x).choose_spec.sub (P.links_exists m y).choose_spec))

theorem pointClass_apply (m : ℕ) (x : P.subgroup) (a : rational M) (h : P.Links m x a) :
    P.pointClass m x = W.project m a :=
  (P.links_exists m x).choose_spec.unique h

theorem pointClass_surjective (m : ℕ) : Function.Surjective (P.pointClass m) := by
  intro u
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (W.isogeny m).range u
  obtain ⟨x,hx⟩ := P.links_onto m a
  exact ⟨x,P.pointClass_apply m x a hx⟩

theorem pointClass_kernel (m : ℕ) (x : P.subgroup) :
    P.pointClass m x = 0 ↔ ∃ v : P.subgroup, x = π ^ m • v :=
  (P.links_exists m x).choose_spec.kernel

theorem generators [Finite (W.quotient 1)] (complete : Complete π) :
    ∃ n : ℕ, ∃ gen : (Fin n → R) →ₗ[R] P.subgroup, Function.Surjective gen := by
  classical
  letI := Fintype.ofFinite (W.quotient 1)
  let e := Fintype.equivFin (W.quotient 1)
  choose v hv using fun i => P.pointClass_surjective 1 (e.symm i)
  let B := Pi.basisFun R (Fin (Fintype.card (W.quotient 1)))
  let gen := B.constr R v
  refine ⟨_,gen,generate complete P.separated gen ?_⟩
  intro y
  refine ⟨B (e (P.pointClass 1 y)),?_⟩
  have h := P.pointClass_kernel 1 (y - gen (B (e (P.pointClass 1 y))))
  rw [pow_one] at h
  apply h.mp
  rw [map_sub,show gen = B.constr R v from rfl,Basis.constr_basis,hv,e.symm_apply_apply,sub_self]

theorem moduleFinite [Finite (W.quotient 1)] (complete : Complete π) : Module.Finite R P.subgroup := by
  obtain ⟨_,f,hf⟩ := P.generators complete
  exact Module.Finite.of_surjective f hf

end Tower.Points
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.generate
#print axioms Selmer.KummerPreimage.Tower.Points.pointClass_surjective
#print axioms Selmer.KummerPreimage.Tower.Points.pointClass_kernel
#print axioms Selmer.KummerPreimage.Tower.Points.generators
#print axioms Selmer.KummerPreimage.Tower.Points.moduleFinite
