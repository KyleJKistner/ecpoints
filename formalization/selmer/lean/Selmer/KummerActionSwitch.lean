import Selmer.KummerActionMarks
import Selmer.ContinuousSwitch

/-!
# From original field data to the continuous switch record

The arithmetic conditions refer to the original decomposition images.
The cochains keep their original global recording group. An independent
unramified coordinate at each place supplies the generators required by
the switch. The final matrix is calculated on the original field.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary LocalQuotient Frobenius OldPrimes ActionSwitch CochainLift
  ResidualRows ProjectiveTables ContinuousFibre DualNumber TrivSqZeroExt Matrix
open scoped Selmer.Pairing

variable {k F Γ Λ S R W V ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra k R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] {f : Translation.Form R W} {c : Cochain f Γ ι}
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S}
  {old : Finset S} {H : Sites Λ S}

section Reduction
variable [StarRing k] [Module k V] [Finite R] {f₀ : Translation.Form k V}
  {π : Λ →* Γ} {L₀ : Λ →* Module.End k V}

/-- Use the original reduction p from the jet data. Nilpotence follows
from the finite local coefficient ring. -/
def Residual.fromJet (A : Sites Γ S) (old : Finset S) (red : JetReduction c π f₀ L₀)
    (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
    (T : S → V →+ V)
    (act : ∀ v, relevant A old v → ∀ w, red.p (c.L (A.σ v) w) = T v (red.p w))
    (sil : ∀ v, relevant A old v → ∀ x, T v x = x → x = 0)
    (inert : ∀ v : old, ∀ a ∈ A.inertia v, ∀ w, red.p (c.L (A.loc v a) w) = red.p w)
    (new : ∀ v, marked A v → ∀ a ∈ A.inertia v,
      c.L (A.loc v a) = 1 ∧ c.b (A.loc v a) = 0) : Residual A old c V where
  J := RingHom.ker red.ρ
  N := Nat.card R
  nil := JetRing.ker_nilpotent (ρ := red.ρ.toRingHom) units
  ρ := red.p
  onto := red.surj
  ker := red.kernel
  T := T
  action := act
  silent := sil
  old_inertia := inert
  new_inertia := new

end Reduction

namespace MarkedRoots
variable {Y : Type} [CommRing Y] (P : ∀ v, Source Y (A.D v) (A.inertia v) (A.fr v))
  (toK : Y →+* k) {B : Places D L A old} (M : MarkedRoots B)
  (eqχ : c.χ = D.cyclo L (algebraMap k R)) (r : Residual A old c V)
  (fix : M.fixed) [Finite W]

/-- Enlarge by the local unramified readings after the field calculation.
The map toK is the identity when the readings are prime-field valued. -/
def record : ActionSwitch.Record D L (sites A P) c old where
  family := B.family.refine P
  marks := M.pair P toK
  apart := M.apart P toK
  cyclo := eqχ
  normal v := refine_normal P (B.integral v (Or.inl v.property)).normal
  oldY v := MarkedRoot.gen P toK v
  newSites v hv := by
    obtain ⟨hs,hi⟩ := B.marks _ c eqχ r v hv
    refine ⟨by rw [LocalQuotient.σ]; exact hs,fun a ha => ?_⟩
    obtain ⟨hL,_,hx,hb,_⟩ := hi _ ((P v).forget_inert ha)
    exact ⟨hL,hx,hb⟩
  fixed v hv h₀ h₁ g := fix v hv h₀ h₁ ((P v).forget g)

section Reduction
variable [StarRing k] [Module k V] {f₀ : Translation.Form k V}
  {L₀ : Λ →* Module.End k V} {s : Square H (sites A P)}

/-- The compatibility of the two residual projections is reflexive for
Residual.fromJet. Inertia and Frobenius tests are on the original sites. -/
def oldResidual (red : JetReduction c s.π f₀ L₀) (same : red.p = r.ρ) :
    (M.record P toK eqχ r fix).OldResidual (s := s) red where
  inert v a ha w := by
    rw [same]
    exact r.old_inertia v _ ((P v).forget_inert ha) w
  fr v := r.T v
  action v w := by
    rw [same,LocalQuotient.σ]
    exact r.action v (Or.inl v.property) w
  silent v := r.silent v (Or.inl v.property)

end Reduction

theorem old_ok [DecidableEq S] (u : S → ι → W) :
    OldData (sites A P) old c ((M.record P toK eqχ r fix).correction u) := by
  apply (old_iff P c _).mpr
  intro v
  simpa only [ActionSwitch.Record.correction,if_pos v.property,LocalQuotient.σ]
    using B.old_data _ c eqχ r v

/-- The normalized cochain does not depend on the auxiliary unramified
coordinates, the fresh tests of inertia, or any choices of local
primitives satisfying the old condition. -/
theorem prepared {u : S → ι → W} (ho : OldData (sites A P) old c u)
    {t : R} (half : t + t = 1) :
    (M.record P toK eqχ r fix).K.prepare c u half =
      (B.family.kummer (algebraMap k R) eqχ).prepare c (fun v => c.primitive (A.σ v)) half := by
  have initial := (old_iff P c u).mp ho
  let K := B.family.kummer (algebraMap k R) eqχ
  change ((B.family.refine P).kummer (algebraMap k R) eqχ).prepare c u half = _
  rw [B.family.other_prepare P c _ eqχ u initial half]
  have he : K.coeff (c.symmetrize half) u =
      K.coeff (c.symmetrize half) (fun v => c.primitive (A.σ v)) := by
    funext v
    have e := c.primitive_unique (B.silent _ c eqχ r v (Or.inl v.property))
      ((initial v).1 (A.fr v))
    simp only [Kummer.coeff,e]
  change K.prepare c u half = K.prepare c _ half
  unfold Kummer.prepare
  rw [he]

theorem value {u : S → ι → W} (ho : OldData (sites A P) old c u)
    {t : R} (half : t + t = 1) (v : S) :
    ((M.record P toK eqχ r fix).K.prepare c u half).value ((sites A P).σ v) =
      ((B.family.kummer (algebraMap k R) eqχ).prepare c
        (fun w => c.primitive (A.σ w)) half).value (A.σ v) := by
  rw [M.prepared P toK eqχ r fix ho half,LocalQuotient.σ]

section Continuous
variable [Fintype S] {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  {s : Square H (sites A P)}
  {T : ScalarRealization.Data H ((D.χ L).comp s.π) N O}
  {E : Diagram H ((Jet.L c (M.record P toK eqχ r fix).dir).comp s.π) N O}
  {u : S → ι → W}

/-- The matrix in Prepared.identify is the transposed difference
calculated on the original finite field record, at the original
Frobenius elements and with the original field-based normalization. -/
theorem matrix (J : Prepared (M.record P toK eqχ r fix) s T E u)
    {t : R[ε]} (ht : t + t = 1) :
    J.matrix ht =
      let half : t.fst + t.fst = 1 := congrArg fst ht
      let b := (B.family.kummer (algebraMap k R) eqχ).prepare c
        (fun v => c.primitive (A.σ v)) half
      (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ := by
  unfold Prepared.matrix
  dsimp only
  rw [M.prepared P toK eqχ r fix J.ho,LocalQuotient.σ,LocalQuotient.σ]
  rfl

end Continuous
end MarkedRoots
end Selmer.KummerAction

#print axioms Selmer.KummerAction.Residual.fromJet
#print axioms Selmer.KummerAction.MarkedRoots.record
#print axioms Selmer.KummerAction.MarkedRoots.oldResidual
#print axioms Selmer.KummerAction.MarkedRoots.old_ok
#print axioms Selmer.KummerAction.MarkedRoots.prepared
#print axioms Selmer.KummerAction.MarkedRoots.value
#print axioms Selmer.KummerAction.MarkedRoots.matrix
