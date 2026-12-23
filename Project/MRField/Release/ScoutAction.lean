import MRField.Release.ScoutPerfect

/-!
# Quotient action and equivariance

No finiteness or choice of a Galois-equivariant section is needed to
pass the representation and the finite-level pairings to the quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5800
namespace MRScout.Pass
open MRField MRScout.Tower MRScout.Reduction Function
open scoped Classical
variable {M N Z G : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    [Group G] [TopologicalSpace G] {D : AddMonoid.End M} {F : AddMonoid.End N}
    {c r : ℕ} {P : Family D Z} {ρ σ : DiscreteAction G M} {s : G → Z → Z}

structure Law (P : Family D Z) (ρ σ : DiscreteAction G M) (s : G → Z → Z) : Prop where
  left : ρ.stable D
  right : σ.stable D
  zero (g : G) : s g 0 = 0
  move (r : ℕ) (g : G) (x y : M) : (D^r) x = 0 → (D^r) y = 0 →
    P.b r (ρ.act g x) (σ.act g y) = s g (P.b r x y)

theorem commute (h : ρ.stable D) (r : ℕ) (g : G) (x : M) :
    (D^r) (ρ.act g x) = ρ.act g ((D^r) x) := DFunLike.congr_fun (h.pow r g).symm.eq x

theorem levelled (h : ρ.stable D) (g : G) {x : M} (hx : (D^r) x = 0) :
    (D^r) (ρ.act g x) = 0 := by rw [commute h,hx,map_zero]

variable (h : Law P ρ σ s)

include h in
theorem preserves (g : G) {y : M} (hy : y ∈ rad P c) : σ.act g y ∈ rad P c := by
  obtain ⟨ky,ey⟩ := (mem P).mp hy
  refine ⟨levelled h.right g ky,fun x hx => ?_⟩
  have he : ρ.act g (ρ.act g⁻¹ x) = x := by
    rw [← end_mul,← map_mul,mul_inv_cancel,map_one]
    rfl
  have kv := levelled h.left g⁻¹ hx
  exact (congrArg (fun t => P.b c t (σ.act g y)) he.symm).trans
    ((h.move c g _ _ kv ky).trans ((congrArg (s g) (ey _ kv)).trans (h.zero g)))

variable (c : ℕ)
local notation "W" => Target P c
local notation "q" => project P c
local notation "E" => parameter P c

def motion (h : Law P ρ σ s) (g : G) : AddMonoid.End W :=
  QuotientAddGroup.lift (rad P c) ((q).comp (σ.act g)) (by
    intro y hy
    exact (QuotientAddGroup.eq_zero_iff _).mpr (preserves h g hy))

def act (h : Law P ρ σ s) : DiscreteAction G W where
  act := {
    toFun := motion c h
    map_one' := by
      apply AddMonoidHom.ext
      intro y
      obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad P c) y
      change q (σ.act 1 v) = q v
      rw [map_one];rfl
    map_mul' := by
      intro i g
      apply AddMonoidHom.ext
      intro y
      obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad P c) y
      change q (σ.act (i*g) v) = q (σ.act i (σ.act g v))
      rw [map_mul];rfl }
  lc y := by
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad P c) y
    exact (σ.lc v).comp q

theorem map (h : Law P ρ σ s) (g : G) (x : M) :
    (act c h).act g (q x) = q (σ.act g x) := rfl

theorem boundary (h : Law P ρ σ s) (g : G) (x : M) :
    (act c h).boundary (q x) g = q (σ.boundary x g) := by
  rw [DiscreteAction.boundary,DiscreteAction.boundary,map,map_sub]

theorem stable (h : Law P ρ σ s) : (act c h).stable E := by
  intro g
  apply AddMonoidHom.ext
  intro y
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad P c) y
  exact congrArg q (DFunLike.congr_fun (h.right g).eq v)

variable {c}

theorem equivariant (h : Law P ρ σ s) (bound : Bounded P c)
    (g : G) (x : M) (y : W) (hx : (D^r) x = 0) (hy : (E^r) y = 0) :
    Descend.value (quotient P c bound) r (ρ.act g x) ((act c h).act g y) =
      s g (Descend.value (quotient P c bound) r x y) := by
  let f := quotient P c bound
  obtain ⟨u,rfl⟩ := level.surj D c P.onto x
  obtain ⟨v,rfl⟩ := f.onto y
  rw [Descend.evaluate f _ _ (levelled h.left g hx) (levelled (stable c h) g hy)
      (ρ.act g u) (σ.act g v) (commute h.left c g u) rfl,
    Descend.evaluate f _ _ hx hy u v rfl rfl]
  exact h.move _ g _ _ (Descend.lifted hx rfl) (high f hy)

end MRScout.Pass
#print axioms MRScout.Pass.preserves
#print axioms MRScout.Pass.equivariant
