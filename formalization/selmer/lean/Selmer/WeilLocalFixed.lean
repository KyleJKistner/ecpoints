import Selmer.WeilLocalConstant
import Selmer.FixedDiagram

/-!
# The actual local chart of a fixed switch diagram

All maps use the constant embedding in the finite group algebra. The
switch condition on this place supplies equivariance. Both the source
and the residue positives are the terms of the specified diagrams.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage
open SwitchRing Boundary Normalize

variable {S Γ G A ι : Type*} [CommRing S] [StarRing S] [Finite S]
  [CommGroup G] [Fintype G] [DecidableEq G] [Group Γ] [Fintype ι] [DecidableEq ι]
  {sites : Sites Γ A} {N : Γ → Filter Γ} {O : ∀ v, sites.D v → Filter (sites.D v)}
  {a : Γ →* Matrix ι ι S} {ν : Γ →* G} (Q : FixedDiagram sites N O a ν)
  (v : A) (fixed : ∀ g, ν (sites.loc v g) = 1)

omit [StarRing S] [Finite S] in
theorem constant_source : Q.source.pos v =
    ConstantPositive.positive (embed G) (Q.base.pos v)
      (Or.inl (fun g => embed_action (sites.loc v g) (fixed g))) := rfl

namespace Data
variable {R T Z' X Y I J : Type*} [CommRing R] [StarRing R] [IsDomain R] [CharZero R]
  [WfDvdMonoid R] [AddCommGroup T] [Module R T] {π : R} {L : sites.D v →* Module.End R T}
  [AddCommGroup Z'] {M : sites.D v →* AddMonoid.End Z'} {W : Tower π L (O v) M}
  {f : Translation.Form R T} {χ : sites.D v →* R} (s : Data W f χ)
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : Submodule R (H π L (O v))} {K : Lattice π L (O v)} {F : Presentation P X Y}
  (U : F.Lift K) (min : F.Minimal) [Fintype I] [Fintype J]
  (e : Basis I R X) (u : Basis J R Y)
  (integral : ∀ z : Z π L (O v), (B π L (O v)).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val))
  {m : ℕ} (B₀ : Level π m L ((specialized a ν 1).comp (sites.loc v)))
  (kill₀ : B₀.ρ (π ^ m) = 0) (base : Q.base.pos v = U.positive B₀)
  {k W₀ : Type*} [Field k] [StarRing k] [AddCommGroup W₀] [Module k W₀]
  {L₀ : Γ →* Module.End k W₀} (D : Diagram sites L₀ N O)
  (q : Level π 1 L (L₀.comp (sites.loc v))) (kill : q.ρ π = 0)
  (residue : D.pos v = U.positive q)
  {p : (ι → GroupRing S G) →+ W₀} (square : ∀ t, p (embed G (B₀.p t)) = q.p t)
  {f' : Translation.Form (GroupRing S G) (ι → GroupRing S G)} {χ' : Γ →* GroupRing S G}
  {f₀ : Translation.Form k W₀} {χ₀ : Γ →* k}
  (red : Chart.Transition p f' χ' f₀ χ₀ (universal a ν) L₀) {n : ℕ}
  (nil : RingHom.ker red.ρ ^ n = ⊥)
  (sc : ∀ r, red.ρ (scalar G (B₀.ρ r)) = q.ρ r)
  (pair : ∀ x y, scalar G (B₀.ρ (f.pair x y)) = f'.pair (embed G (B₀.p x)) (embed G (B₀.p y)))
  (char : ∀ g, scalar G (B₀.ρ (χ g)) = χ' (sites.loc v g))

set_option maxHeartbeats 1800000 in
/-- A component of the chart family required by the mixed model. -/
def fixedChart : Chart p (RingHom.ker red.ρ) f' (χ'.comp (sites.loc v)) f₀
    (χ₀.comp (sites.loc v)) (Q.source.pos v) (D.pos v) := by
  rw [constant_source Q v fixed,base,residue]
  exact s.constantChart U min e u B₀ kill₀ (scalar G) (embed G)
    (fun r x => (mapVector (ι := ι) (scalar G)).map_smulₛₗ r x)
    (fun g => embed_action (sites.loc v g) (fixed g)) q kill square integral
    (MixedModel.localize red (sites.loc v)) nil sc pair char

end Data
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.constant_source
#print axioms Selmer.WeilLocal.Data.fixedChart
