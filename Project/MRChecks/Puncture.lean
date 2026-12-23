import MRChecks.Charts
import MRChecks.Lifted

/-!
# One interpolation supplies every local comparison

The local cup and the restrictions of the two integral polynomials are
tied to the global cup used for the obstruction. The inputs at a place
describe the two actions, orthogonality and the proper vertices. The
missing values are chosen globally and work at all places at once.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Puncture
open Finset MRChecks.Cochains MRChecks.Expansion MRChecks.Digits MRChecks.Lifted
open MRChecks.Power MRChecks.Interpolation MRChecks.Sites

variable {ι R S G M T N T' C D : Type} [DecidableEq ι] [CommRing R] [CommRing S]
    [Group G] [AddCommGroup M] [Module S M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T]
    [AddCommGroup N] [Module S N] [DistribMulAction G N]
    [AddCommGroup T'] [DistribMulAction G T'] [AddCommGroup C] [AddCommGroup D]
    {π : R} {z : ι} {J : Finset ι}
    (A : Box π z J G S M T) (Y : Box π z J G S N T')
    {Place : Type} {P Q E : Place → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (E i)]
    [∀ i, Module R (P i)] [∀ i, Module R (Q i)] [∀ i, Module R (E i)]
    (L : Tests A P) (K : Tests Y Q)
    (B : M →+ N →+ C) (B' : T →+ T' →+ D) (proj : C →+ D)
    (loc : ∀ i, (G → G → D) →+ E i)

structure Places where
  Z : Place → Type
  [az : ∀ i, AddCommGroup (Z i)]
  [mz : ∀ i, Module R (Z i)]
  obs : ∀ i, (G → G → D) →+ Z i
  projH : Finset ι → C →+ D
  at_top : projH J = proj
  bottom : ∀ i, P i →ₗ[R] Q i →ₗ[R] Z i
  pairing : ∀ i, P i →ₗ[R] Q i →ₗ[R] E i
  compatible : ∀ i (f : G → A.U) (g : G → Y.U) (x : P i) (y : Q i),
    L.restrict i f - x ∈ multiples π (#J+2) (P i) →
    K.restrict i g - y ∈ multiples π (#J+2) (Q i) →
    loc i (cup B' (upper A f) (upper Y g)) = pairing i x y
  charts : ∀ i, Charts.Cell π z J (pairing i) (L.condition i) (K.condition i)
    (polynomial A L i) (polynomial Y K i) (bottom i)
    (fun H => obs i (fun g h => projH H (cup B (old A) (old Y) g h)))
    (loc i (fun g h => proj (cup B (prime A) (old Y) g h)))

attribute [instance] Places.az Places.mz

variable (V : Places A Y L K B B' proj loc)
include V

theorem conditions :
    Local A L (#J) (evaluation A) ∧ Local Y K (#J) (evaluation Y) := by
  have both (i : Place) := Charts.low (V.charts i) A.out (L.sat i) (K.sat i)
    (Lifted.zero A L i) (Lifted.zero Y K i)
  constructor
  · intro i
    rw [specialize]
    exact (both i).1
  · intro i
    rw [specialize]
    exact (both i).2

theorem sites (Lx : Ladder A L) (Ly : Ladder Y K)
    {f : G → A.U} {g : G → Y.U}
    (fx : FromHigh A L Lx f) (gy : FromHigh Y K Ly g) (eg : Digits.near Y g) (i : Place) :
    Comparison ι R (P i) (Q i) (E i) π z J
      (loc i (cup B' (formal A - upper A f) (upper Y g)))
      (loc i (fun j k => proj (cup B (prime A) (old Y) j k))) := by
  obtain ⟨x,hx,ex⟩ := choose_local A L Lx fx i
  obtain ⟨y,hy,ey⟩ := choose_local Y K Ly gy i
  have form : formal A - upper A f = upper A (evaluation A - f) := by
    funext t
    simp only [formal,upper,evaluation,Pi.sub_apply,map_sub]
  have finite : L.restrict i (evaluation A - f) -
      (eval π (polynomial A L i) (insert z J) - x) ∈ multiples π (#J+2) (P i) := by
    rw [map_sub,specialize,sub_sub_sub_cancel_left,← neg_sub]
    exact (multiples π (#J+2) (P i)).neg_mem ex
  rw [form,V.compatible _ _ _ _ _ finite ey]
  exact Charts.compare (V.charts i) A.out (L.sat i) (K.sat i) (Lifted.zero A L i)
    (Lifted.zero Y K i) hx hy (close_at Y K eg i ey)


theorem vanish (i : Place) (H : Finset ι) (sub : H ⊆ J) :
    V.obs i (fun g h => V.projH H (cup B (old A) (old Y) g h)) = 0 :=
  Charts.old_zero (V.charts i) A.out (L.sat i) (K.sat i) (Lifted.zero A L i)
    (Lifted.zero Y K i) H sub

end MRChecks.Puncture
#print axioms MRChecks.Puncture.vanish
#print axioms MRChecks.Puncture.conditions
#print axioms MRChecks.Puncture.sites
