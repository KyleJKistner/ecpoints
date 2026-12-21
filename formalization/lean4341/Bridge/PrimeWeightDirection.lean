import Mathlib.Algebra.Field.ZMod
import Bridge.PrimeWeightSites

/-!
# Independent nonzero weights at the two marked primes

Following Selmer.MarkedPair, compute the two local readings.
The local generators are reciprocally rescaled, so the original
Brauer normalizations apply to both without any change of sign.
-/

set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 600000

namespace ECPoints.Global.Prime.Excision.Weight.Frame
open Selmer Cyclotomic KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  LocalSwitch
open scoped Selmer.Pairing

variable {F Γ Λ S W ι : Type*} [Field F] [Group Γ] [Group Λ]
  {p : ℕ} [Fact p.Prime] {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}
  {A : Sites Γ S} {v : S} (B : Frame A p)
  (P : Cyclotomic.Pair D L A) (R : Type*) [CommRing R] [Algebra (ZMod p) R]
def direction : Direction Γ R where
  ψ g := algebraMap (ZMod p) R
    ((B.a A.q₁).val * P.second.η.ψ g - (B.a A.q₀).val * P.first.η.ψ g)
  add g h := by rw [P.second.η.add,P.first.η.add,mul_add,mul_add,add_sub_add_comm,map_add]

theorem real [StarRing R] (g : Γ) :
    star ((B.direction P R).ψ g) = (B.direction P R).ψ g := D.star_base _ _

theorem left (g : A.D A.q₀) (hg : g ∈ A.inertia A.q₀) :
    (B.direction P R).ψ (A.loc A.q₀ g) +
      (1 : R) * algebraMap (ZMod p) R ((B.radical P.first.κ).ψ g) = 0 := by
  simp only [direction, radical, P.second.unram P.first.site P.coprime.symm g hg,
    P.first.inert g hg, mul_zero,zero_sub,map_neg,one_mul,neg_add_cancel]

theorem right (g : A.D A.q₁) (hg : g ∈ A.inertia A.q₁) :
    (B.direction P R).ψ (A.loc A.q₁ g) +
      (-1 : R) * algebraMap (ZMod p) R ((B.radical P.second.κ).ψ g) = 0 := by
  simp only [direction, radical, P.first.unram P.second.site P.coprime g hg,
    P.second.inert g hg,mul_zero,sub_zero,neg_one_mul,add_neg_cancel]

variable {old : Finset S} (U : Family D L A old)

theorem old_unram (h : P.Apart U) (w : old) (a : A.D w) (ha : a ∈ A.inertia w) :
    (B.direction P R).ψ (A.loc w a) = 0 := by
  simp only [direction,P.first.unram (U.site w) (h w).1.symm a ha,
    P.second.unram (U.site w) (h w).2.symm a ha,mul_zero,sub_self,map_zero]

variable {R} [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} (c : Cochain f Γ ι)
  (eqχ : c.χ = D.cyclo L (algebraMap (ZMod p) R))
  {H : Sites Λ S} (s : Square H A) {N : Λ → Filter Λ}
  {O : ∀ w, H.D w → Filter (H.D w)} [Fintype S]
  (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O)

theorem inv {M : Cyclotomic.Mark D L A v} (hm : Cyclotomic.Pair.Normalized s T M) :
    T.inv v (fun g h => (B.generator M.y).y (s.r v g) *
      (B.radical M.κ).ψ (s.r v h)) = 1 := by
  simp only [B.normalized]
  exact hm

variable [FiniteDimensional (ZMod p) R] [DecidableEq S]

include eqχ in
theorem readings {t : R} (half : t+t=1)
    (kill : ∀ z : LocalOne B.sites R,
      (B.square s).reduced (T.dual R) (0, localD B.sites c.χ z) = 0)
    (h₀ : Cyclotomic.Pair.Normalized s T P.first)
    (h₁ : Cyclotomic.Pair.Normalized s T P.second)
    (v : S) (hv : v = A.q₀ ∨ v = A.q₁) :
    ∃ Y : Generator B.sites R v,
      (B.square s).reduced (T.dual R)
        (0,Y.supported (B.sites.atLocal (B.direction P R) v) c.χ) = B.sites.weight 1 v := by
  rcases hv with rfl | rfl
  · rw [Sites.weight,ite_eq_left rfl]
    exact ⟨_, local_trace (B.direction P R) c.χ (B.generator P.first.y)
      (B.radical P.first.κ) 1 (B.square s) T kill
      (by rw [eqχ]; exact P.first.site.cyclotomic _) half (B.left P R) (B.inv s T h₀)⟩
  · rw [Sites.weight,ite_eq_right A.distinct.symm,ite_eq_left rfl]
    exact ⟨_, local_trace (B.direction P R) c.χ (B.generator P.second.y)
      (B.radical P.second.κ) (-1) (B.square s) T kill
      (by rw [eqχ]; exact P.second.site.cyclotomic _) half (B.right P R) (B.inv s T h₁)⟩

end ECPoints.Global.Prime.Excision.Weight.Frame
#print axioms ECPoints.Global.Prime.Excision.Weight.Frame.readings
