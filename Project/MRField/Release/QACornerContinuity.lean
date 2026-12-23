import MRField.Release.QACornerBox
import MRChecks.Sites
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Local constancy from the proper vertices

The local constancy needed in the absolute bar complex follows from
continuity at every precision of the proper integral vertices. In the
old and mixed products one can eliminate the action on the right by the
crossed law. This also works for descent to the old support.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace QACorner
open Finset MRChecks MRChecks.Expansion MRChecks.Cochains MRChecks.Interpolation
open MRChecks.Power Filter Topology
open Function (uncurry comp_apply)
variable {R G U V : Type} [CommRing R] [TopologicalSpace G]
    [AddCommGroup U] [Module R U] [AddCommGroup V]

def adic (π : R) (G U : Type) [TopologicalSpace G] [AddCommGroup U] [Module R U] :
    Submodule R (G → U) where
  carrier := {x | ∀ (n : ℕ) (g : G), ∀ᶠ h in 𝓝 g, x h - x g ∈ multiples π n U}
  zero_mem' := by
    intro n g
    exact Eventually.of_forall fun h => by simp
  add_mem' := by
    intro x y hx hy n g
    filter_upwards [hx n g,hy n g] with h u v
    simp only [Pi.add_apply,add_sub_add_comm]
    exact Submodule.add_mem _ u v
  smul_mem' := by
    intro c x hx n g
    filter_upwards [hx n g] with h u
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
    exact Submodule.smul_mem _ c u

variable {π : R}

theorem adic_sat (reg : regular π U) : Faces.Sat π (adic π G U) := by
  intro n x hx m g
  filter_upwards [hx (n+m) g] with h he
  obtain ⟨y,hy⟩ := he
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,pow_add,mul_smul] at hy
  exact ⟨y,reg _ hy⟩

theorem adic_lc (r : U →+ V) (n : ℕ) (kills : ∀ x ∈ multiples π n U, r x = 0)
    {f : G → U} (hf : f ∈ adic π G U) : IsLocallyConstant (r ∘ f) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  filter_upwards [hf n g] with h e
  exact sub_eq_zero.mp ((map_sub r _ _).symm.trans (kills _ e))

theorem cup_lc {G M N C : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup C] [DistribMulAction G N]
    (B : M →+ N →+ C) {x : G → M} {y : G → N} (h : Crossed y)
    (lx : IsLocallyConstant x) (ly : IsLocallyConstant y) :
    IsLocallyConstant (uncurry (cup B x y)) := by
  have e : uncurry (cup B x y) =
      fun u : G × G => B (x u.1) (y (u.1*u.2) - y u.1) := by
    funext u
    rw [h,add_sub_cancel_left]
    rfl
  rw [e]
  exact (lx.comp_continuous continuous_fst).comp₂
    ((ly.comp_continuous continuous_mul).sub (ly.comp_continuous continuous_fst))
    (fun a b => B a b)

variable {ι M T : Type} [DecidableEq ι] [Group G] {z : ι} {J : Finset ι} {p : ℕ}
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T] (X : Box π z J G (ZMod p) M T)

/-- This hypothesis concerns only the actually supplied vertices. -/
def ContinuousFaces :=
  ∀ H ⊂ insert z J, (fun g => eval π (X.raw g) H) ∈ adic π G X.U

theorem continuous_coeff (l : ContinuousFaces X) (I : Finset ι) (hi : I ⊆ insert z J) :
    Lifted.coeff X I ∈ adic π G X.U := by
  have e (H) : eval π (Lifted.coeff X) H = fun g => eval π (X.raw g) H := by
    funext g
    simp only [eval,sum_apply,Pi.smul_apply,Lifted.coeff]
  exact Sites.fixed_coeff (adic_sat X.regular)
    (show Lifted.coeff X (insert z J) = 0 from funext X.missing)
    (fun H h => by rw [e]; exact l _ h) _ hi

theorem red_lc (l : ContinuousFaces X) (I : Finset ι) (hi : I ⊆ insert z J) :
    IsLocallyConstant (fun g => X.red (X.raw g I)) := by
  apply adic_lc X.red.toAddMonoidHom 1 _ (continuous_coeff X l I hi)
  rintro x ⟨u,rfl⟩
  change X.red (π^1 • u) = 0
  rw [pow_one,map_smul,X.killed]

theorem formal_lc (l : ContinuousFaces X) : IsLocallyConstant (formal X) := by
  have e : Lifted.evaluation X = eval π (Lifted.coeff X) (insert z J) := by
    funext g
    simp only [Lifted.evaluation,eval,sum_apply,Pi.smul_apply,Lifted.coeff]
  apply adic_lc X.hi (#J+2) X.kills (f := Lifted.evaluation X)
  rw [e,eval]
  exact (adic π G X.U).sum_mem fun H h =>
    (adic π G X.U).smul_mem _ (continuous_coeff X l H (mem_powerset.mp h))

theorem packed_lc {x : G → M}
    (h : ∀ I ⊆ J, IsLocallyConstant (fun g => X.read I (x g))) : IsLocallyConstant x := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have all (S : Finset (Finset ι)) (hs : S ⊆ J.powerset) :
      ∀ᶠ t in 𝓝 g, ∀ I ∈ S, X.read I (x t) = X.read I (x g) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert I S _ ih =>
      obtain ⟨hi,hh⟩ := insert_subset_iff.mp hs
      filter_upwards [(h I (mem_powerset.mp hi)).eventually_eq g,ih hh] with t u v
      exact fun K hk => (mem_insert.mp hk).elim (by rintro rfl; exact u) (v _)
  filter_upwards [all J.powerset (Subset.refl _)] with t u
  exact X.unique _ _ fun I hi => u _ (mem_powerset.mpr hi)

theorem old_lc (l : ContinuousFaces X) : IsLocallyConstant (old X) := by
  apply packed_lc X
  intro I hi
  simp only [old,X.coeff _ _ hi,comp_apply]
  exact red_lc X l I (hi.trans (subset_insert _ _))

theorem prime_lc (l : ContinuousFaces X) : IsLocallyConstant (prime X) := by
  apply packed_lc X
  intro I hi
  simp only [prime,X.coeff _ _ hi,comp_apply,Action.part]
  exact red_lc X l _ (insert_subset_insert z hi)

end QACorner
#print axioms QACorner.adic_sat
#print axioms QACorner.cup_lc
#print axioms QACorner.formal_lc
#print axioms QACorner.old_lc
#print axioms QACorner.prime_lc
