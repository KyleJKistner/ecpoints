import Bridge.CommonHistoryScalar

/-!
# Which old places remain in a scheduled field

Only the baseline, the two auxiliary marks and already selected prime
pairs occur in the support, even if the full source contains more places.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}



open Selmer.SwitchRing.Frame.Arithmetic

def priorSupport (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (M : Set Nat.Primes) (U : Finset Nat.Primes) : Set Nat.Primes :=
  {v | ((IsBadPrime E p v ∨ IsRamifiedAt v χ) ∧ ¬Quiet E p v) ∨ v ∈ M ∨ v ∈ U}

namespace RetainedSites
variable {S : SwitchSource E χ δ} (B : RetainedSites S)

theorem prior_support :
    B.support = priorSupport E χ (markedSet S.marks) B.previous := by
  ext v
  constructor
  · rintro (⟨hv,hn⟩|hv)
    · rw [S.support] at hv
      rcases hv with (h|h|⟨i,g,hg,h⟩)|h
      · exact Or.inl ⟨Or.inl h,hn⟩
      · exact Or.inl ⟨Or.inr h,hn⟩
      · have hv : v ∈ S.sites := S.includes (Or.inr (Or.inr ⟨i,g,hg,h⟩))
        have e := Higher.factors_loc p k (decode p k (δ i)) (S.changeBy i) (S.actual i) v g
        have ez := (unchanged _ _).mp (S.fixed ⟨v,hv⟩ hn g) i
        have ev : (coord p k).symm (δ i (North.loc v g)).toAdd = 0 := e.symm.trans ez
        exact (h (Multiplicative.toAdd.injective ((coord p k).symm.injective
          (ev.trans (map_zero _).symm)))).elim
      exact Or.inr (Or.inl h)
    exact Or.inr hv
  rintro (⟨hv,hn⟩|hv)
  · exact Or.inl ⟨S.includes (hv.imp_right Or.inl),hn⟩
  exact Or.inr hv

end RetainedSites

end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.prior_support
