import MRField.Release.ScoutTop
import MRChecks.Local

/-!
# Last coefficient without a linear functional on the coefficient order

Level inclusions and the two parameter powers already give exactly the
compatibility used by the cochain and local-error formulas.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5600
namespace MRScout.Scalar
open MRField MRScout.Tower MRScout.Reduction MRChecks.Cochains
variable {M N Z G : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    [Group G] [TopologicalSpace G] {D : AddMonoid.End M} {F : AddMonoid.End N}
    {c : ℕ} {P : Family D Z} (f : Cover P F c)

abbrev action (ρ : DiscreteAction G M) : DistribMulAction G M where
  smul g x := ρ.act g x
  one_smul x := by change ρ.act 1 x = x; rw [map_one]; rfl
  mul_smul g t x := by change ρ.act (g*t) x = _; rw [map_mul]; rfl
  smul_zero g := map_zero (ρ.act g)
  smul_add g := map_add (ρ.act g)

def pair (r : ℕ) : level D r →+ level F r →+ Z :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => Descend.value f r x.val y.val)
    (fun y z => Descend.right f _ _ _ x.property y.property z.property))
    (fun x w => AddMonoidHom.ext fun y => Descend.left f _ _ _ x.property w.property y.property)

def inject (D : AddMonoid.End M) (r n : ℕ) : level D r →+ level D (r+n) :=
  AddSubgroup.inclusion (level.mono D (Nat.le_add_right r n))

def shift (D : AddMonoid.End M) (r i : ℕ) : AddMonoid.End (level D r) :=
  level.map r (D^i) (by
    intro x
    exact DFunLike.congr_fun ((Commute.refl D).pow_left i).eq x)

theorem top (r n : ℕ) (x : level D r) (y : level F (r+n)) :
    pair f (r+n) (inject D r n x) y = pair f r x (level.reduce F r n y) :=
  Descend.reverse f _ _ x.property y.property

theorem last (r n i j : ℕ) (hij : i+j=n) (x : level D (r+n)) (y : level F (r+n)) :
    pair f (r+n) (shift D _ i x) (shift F _ j y) =
      pair f r (level.reduce D r n x) (level.reduce F r n y) :=
  Descend.split f i j hij _ _ x.property y.property

variable {ρ : DiscreteAction G M} {σ : DiscreteAction G N}

theorem reduce_act (hs : σ.stable F) (r n : ℕ) :
    letI := action (level.action (r+n) hs)
    letI := action (level.action r hs)
    ∀ (g : G) (y : level F (r+n)), level.reduce F r n (g • y) = g • level.reduce F r n y :=
  fun g y => Subtype.ext (Pass.commute hs n g y.val)

theorem shift_act (hs : σ.stable F) (r i : ℕ) :
    letI := action (level.action r hs)
    ∀ (g : G) (y : level F r), shift F r i (g • y) = g • shift F r i y :=
  fun g y => Subtype.ext (Pass.commute hs i g y.val)

section laws
variable [DistribMulAction G Z] {τ : DiscreteAction G M}
  (h : Pass.Law P ρ τ (fun g z => g • z)) (bd : Bounded P c)

theorem equivariant (r : ℕ) :
    letI := action (level.action r h.left)
    letI := action (level.action r (Pass.stable c h))
    Equivariant G (pair (quotient P c bd) r) :=
  fun g x y => (Pass.equivariant h bd g _ _ x.property y.property).symm

end laws
end MRScout.Scalar
#print axioms MRScout.Scalar.equivariant
#print axioms MRScout.Scalar.last
