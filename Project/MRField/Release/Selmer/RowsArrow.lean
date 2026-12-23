import MRField.Release.Selmer.RowsTransfer

/-!
# Transfer on the actual continuous complexes

The pullback need only preserve the positive terms in degrees one and
two. No map on presentations, compatibility of auxiliary splittings,
or second cup isometry is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Arrow.Fits

open Matrix Reduction Filter Boundary RawFibre Subcomplex ContinuousFibre

variable {Γ Λ S S' E V ι : Type*} [Group Γ] [Group Λ] [CommRing E] [StarRing E]
  [AddCommGroup V] [Module E V] [Fintype ι] [DecidableEq ι] [Finite E]
  {A : Sites Γ S} {B : Sites Λ S'} {e : Arrow A B}
  {L : Γ →* Module.End E V} {L' : Λ →* Module.End E V}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {N' : Λ → Filter Λ} {O' : ∀ v, B.D v → Filter (B.D v)}
  {F : Diagram A L N O} {K : Diagram B L' N' O'} (C : e.Fits F K)
  {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module E P] [Module E Q]
  {J : ℕ → Type*} [∀ i, AddCommGroup (J i)] [∀ i, Module E (J i)]
  {J' : ℕ → Type*} [∀ i, AddCommGroup (J' i)] [∀ i, Module E (J' i)]
  {g : F.Y →ₗ[E] J 0} {g' : K.Y →ₗ[E] J' 0}
  {d : ∀ i, J i →ₗ[E] J (i+1)} {d' : ∀ i, J' i →ₗ[E] J' (i+1)}
  {j : P →ₗ[E] J 0} {j' : Q →ₗ[E] J' 0}
  {M M' : Matrix ι ι E} {I : Ideal E} {t : E}
  {T : Tail.Model F.differential₀ F.differential₁ g d j (Reduction.action M)}
  {U : Tail.Model K.differential₀ K.differential₁ g' d' j' (Reduction.action M')}
  {h : (ι → E) →ₗ[E] F.X} {h' : (ι → E) →ₗ[E] K.X}
  {f : Translation.Form E V} {χ : Γ →* E} {χ' : Λ →* E}
  {tr : A.Top E →ₗ[E] E} {tr' : B.Top E →ₗ[E] E}
  (src : Admissible A L F.X F.Y F.B f χ N O)
  (dst : Admissible B L' K.X K.Y K.B f χ' N' O')
  (kill : Descends A χ tr N O) (kill' : Descends B χ' tr' N' O')
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (sim' : ∀ g x y, f.pair (L' g x) (L' g y) = χ' g * f.pair x y)
  (criterion : ∀ y, g y = 0 ↔ upper A L y.val = 0)
  (criterion' : ∀ y, g' y = 0 ↔ upper B L' y.val = 0)
  (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r)


include criterion criterion' fix in
set_option maxHeartbeats 600000 in
/-- The two normalized minimal matrices are joined by a single edge
from the cochain pullback, residual alignment of the prescribed lifts
and compatibility on compact trace values. -/
theorem joined
    (model : Presentation.IsPresentation I t h (src.evaluated kill sim F.stable).cups T)
    (model' : Presentation.IsPresentation I t h' (dst.evaluated kill' sim' K.stable).cups U)
    (align : ∀ i, ∃ w, C.one (h (Pi.single i 1)) -
      (h' (Pi.single i 1) + K.differential₀ w) ∈ I • (⊤ : Submodule E K.X))
    (iso : ∀ x : F.X, ∀ y : F.Y, F.differential₁ x ∈ I • (⊤ : Submodule E F.Y) →
      upper A L y.val = 0 →
      Ideal.Quotient.mk I (tr' (left B f L' (C.two y).val (C.one x).val)) =
      Ideal.Quotient.mk I (tr (left A f L y.val x.val))) :
    Transfer.Joined I M M' := by
  have H := src.inputs kill sim (stable := F.stable) criterion
  have H' := dst.inputs kill' sim' (stable := K.stable) criterion'
  refine Transfer.of_presentations model model' C.one C.two align fix C.comm
    (C.cycles_of_criterion criterion criterion') ?_ ?_ ?_ ?_
  · exact fun _ _ hx hy => BarSymmetry.residual_skew H fix hx hy
  · exact fun _ _ hx hy => BarSymmetry.residual_skew H' fix hx hy
  · exact BarSymmetry.boundary (C := J') H'
      (dst.bottomInputs kill' sim' (low := K.low))
  · exact fun x y hx hy => iso x y hx ((criterion y).mp hy)

end Selmer.ExcisionTrace.Arrow.Fits

#print axioms Selmer.ExcisionTrace.Arrow.Fits.joined
