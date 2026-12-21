import Bridge.PrimeWeightRecord

/-!
# The weighted matrix on the unrefined Galois record

The old simultaneous correction requires no knowledge of the weights.
The generator choices for the two new primes disappear upon taking
the prescribed weighted difference of the original cochain.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace ECPoints.Global.Prime.Excision.Weight
open Selmer KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Primitive
open Matrix Reduction ResidualSplitting Selmer.ActionSwitch Filter LocalQuotient
open scoped Selmer.Pairing

variable {p : ℕ} [Fact p.Prime] {F R Γ Λ S W V ι : Type*} [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra (ZMod p) R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {D : Roots (ZMod p) F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {old : Finset S}
  {N : Λ → Filter Λ} (X : Sources (ZMod p) A N)
  {P : KummerAction.Places D L A old} (M : MarkedRoots P)
  (B : Frame (sites A X.source) p)
  (eqχ : c.χ = D.cyclo L (algebraMap (ZMod p) R))
  [AddCommGroup V] (r : Residual A old c V) [Finite W]

variable [DecidableEq S] [Fintype S] [FiniteDimensional (ZMod p) R]
  {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full ((Jet.L c (dir X M B R)).comp X.π) N X.O}
  {u : S → ι → W}
  (fixed : Fixed X M B) (pos : E.AtFixed (s := X.joint) u old)
  (h₀ : Cyclotomic.Pair.Normalized X.joint T (pair X M).first)
  (h₁ : Cyclotomic.Pair.Normalized X.joint T (pair X M).second)
  (good : ∀ v, (E.pos v).Good (Jet.form f) (((Jet.chi c).comp X.π).comp (X.full.loc v)))
  (terms : ∀ v, (E.pos v).Terms)

def normalized (P : KummerAction.Places D L A old)
    (eqχ : c.χ = D.cyclo L (algebraMap (ZMod p) R)) (odd : (2 : ZMod p) ≠ 0) :
    Cochain f Γ ι :=
  let half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  let z := (JetRing.half (ZMod p) R).fst
  (P.family.kummer (algebraMap (ZMod p) R) eqχ).prepare c
    (fun v => c.primitive (A.σ v)) (show z + z = 1 from half)

def target (P : KummerAction.Places D L A old)
    (eqχ : c.χ = D.cyclo L (algebraMap (ZMod p) R)) (odd : (2 : ZMod p) ≠ 0)
    (a : S → (ZMod p)ˣ) : Matrix ι ι R :=
  let b := normalized P eqχ odd
  (algebraMap (ZMod p) R (a A.q₁).val • b.value (A.σ A.q₁) -
    algebraMap (ZMod p) R (a A.q₀).val • b.value (A.σ A.q₀))ᵀ

variable (odd : (2 : ZMod p) ≠ 0)

theorem prepared :
    let J := witness X M B eqχ r fixed pos h₀ h₁ good terms
    let z := (JetRing.half (ZMod p) R).fst
    J.K.prepare c (correct A c old u)
      (show z+z=1 from congrArg fst (JetRing.half_spec R odd)) = normalized P eqχ odd := by
  let J := witness X M B eqχ r fixed pos h₀ h₁ good terms
  let z := (JetRing.half (ZMod p) R).fst
  have half : z+z=1 := congrArg fst (JetRing.half_spec R odd)
  let u' := correct A c old u
  have initial := (old_iff X.source c u').mp J.ho
  let K := P.family.kummer (algebraMap (ZMod p) R) eqχ
  change ((P.family.refine X.source).kummer (algebraMap (ZMod p) R) eqχ).prepare c u' half =
    K.prepare c (fun v => c.primitive (A.σ v)) half
  rw [P.family.other_prepare X.source c _ eqχ u' initial half]
  have he : K.coeff (c.symmetrize half) u' =
      K.coeff (c.symmetrize half) (fun v => c.primitive (A.σ v)) := by
    funext v
    simp only [Kummer.coeff,u',correct,ite_eq_left v.property]
  change K.prepare c u' half = _
  unfold Kummer.prepare
  rw [he]

include r in
omit [DecidableEq S] [Fintype S] [FiniteDimensional (ZMod p) R] in
theorem power_value (v : S) (hv : marked A v) :
    (normalized P eqχ odd).value (B.sites.σ v) =
      algebraMap (ZMod p) R (B.a v).val • (normalized P eqχ odd).value (A.σ v) := by
  have hs : (normalized P eqχ odd).Silent ((sites A X.source).σ v) := by
    rw [LocalQuotient.σ]
    exact P.silent _ c eqχ r v (Or.inr hv)
  rw [B.value _ _ hs,LocalQuotient.σ]

theorem matrix :
    (witness X M B eqχ r fixed pos h₀ h₁ good terms).result (JetRing.half_spec R odd) =
      target P eqχ odd B.a := by
  unfold Witness.result
  dsimp only
  have e := prepared X M B eqχ r fixed pos h₀ h₁ good terms odd
  dsimp only at e
  rw [e]
  change ((normalized P eqχ odd).value (B.sites.σ A.q₁) -
    (normalized P eqχ odd).value (B.sites.σ A.q₀))ᵀ = _
  rw [power_value X B eqχ r odd _ (Or.inr rfl),
    power_value X B eqχ r odd _ (Or.inl rfl)]
  rfl

end ECPoints.Global.Prime.Excision.Weight
#print axioms ECPoints.Global.Prime.Excision.Weight.matrix
