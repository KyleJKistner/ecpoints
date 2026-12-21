import Bridge.RelativePrimeEquiv
import Bridge.RelativeCertificate
import Bridge.NorthCertificate

/-!
# Prime-order presentations certify the first relative layer

The identification works at each fixed precision for the same specialized
matrix. No change of coefficients or of the signs of the characters occurs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200

namespace ECPoints.RelativeTwist.Prime
open Function Selmer
open Selmer.SwitchRing.Frame
open scoped Fin.CommRing Classical

variable (p : Nat.Primes)
local notation "D" => Fin (p.val ^ (0+1))
local notation "B" => kernel (pow_succ p.val 0)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Global.NorthBridge.Signed ECPoints.PadicChart Selmer.KummerPreimage
variable (E : WeierstrassCurve ℚ) (χ : Additive GQ →+ Fin p.val)
local notation "β" => raise p χ

open FibreSubgroup Topology ECPoints.Global.NorthBridge
variable (K : Coef.Model p.val p.val)
local notation "C" => K.C
local notation "M" => absoluteModule E p (C)
local notation "H" => absoluteRep E p (C) χ
local notation "L" => rep (B) E p (β)
local notation "S" => absoluteSelWith E p (C) χ
local notation "V" => sel (B) E p (β)

variable [E.IsElliptic]
local notation "W" => selModule E p 0 (β) (model p K)
open ECPoints.Global Selmer.Duality Selmer.Normalize Matrix Selmer.SwitchRing


def duals (t : K.A) :
    letI := M
    letI := W
    letI := Characters.contragredient p.val K.A (S)
    letI := Characters.contragredient p.val K.A (V)
    ModScalar ((S) →+ SAV.Selmer.QpZp p.val) t ≃ₗ[K.A] ModScalar ((V) →+ SAV.Selmer.QpZp p.val) t :=
  letI := M
  letI := W
  ((Characters.finiteDualEquiv p.val K.A (S) t).symm.trans
    (AllPlaces.charactersMod (selEquiv p E χ K) (Pruefer p.val) t)).trans
      (Characters.finiteDualEquiv p.val K.A (V) t)

private theorem transfer {R U X Y : Type} [CommRing R] [AddCommGroup U] [AddCommGroup X]
    [AddCommGroup Y] [Module R U] [Module R X] [Module R Y] (f : X ≃ₗ[R] Y) :
    Nonempty (U ≃ₗ[R] X) ↔ Nonempty (U ≃ₗ[R] Y) :=
  ⟨fun ⟨e⟩ => ⟨e.trans f⟩, fun ⟨e⟩ => ⟨e.trans f.symm⟩⟩

set_option maxHeartbeats 4000000 in
theorem presents_iff {m d : ℕ} (Y : Matrix (Fin d) (Fin d) (K.C.R m)) :
    Signed.Presents E p K χ m Y ↔ RelativeTwist.Presents E p 0 (β) (model p K) m Y := by
  let := M
  let := W
  let := Characters.contragredient p.val K.A (S)
  let := Characters.contragredient p.val K.A (V)
  let _ : Module K.A (Coker Y) := Module.compHom (Coker Y) ((C).fJ m)
  have t := transfer (U := Coker Y) (duals p E χ K ((C).π^m))
  exact t

theorem bounded_iff (r : ℕ) :
    NorthBridge.Bounded E p χ r ↔
      RelativeTwist.Bounded E p 0 (β) (model p (Coef.prime p.val)) r :=
  letI := absoluteModule E p (Coef.prime p.val).C
  letI := selModule E p 0 (β) (model p (Coef.prime p.val))
  Characters.kill_equiv (selEquiv p E χ (Coef.prime p.val)) ((Coef.prime p.val).C.π ^ r)


theorem presents_reindex (ξ : Additive GQ →+ (D)) {m d : ℕ}
    (Y : Matrix (Fin d) (Fin d) (K.C.R m)) :
    Signed.Presents E p K ((collapse p).toAddMonoidHom.comp ξ) m Y ↔
      RelativeTwist.Presents E p 0 ξ (model p K) m Y := by
  rw [presents_iff]
  have h : raise p ((collapse p).toAddMonoidHom.comp ξ) = ξ := by
    exact AddMonoidHom.ext fun g => (collapse p).symm_apply_apply (ξ g)
  rw [h]

theorem matrices_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (γ : (ι → Fin p.val) → Additive GQ →+ Fin p.val) {m : ℕ} (hm : 0 < m) (d : ℕ) :
    SwitchInput.Matrices E p K γ hm d ↔
      ∃ Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m ι),
        Δᴴ = -Δ ∧ Δ.map (Frame.ρ K.C hm ι) = 0 ∧
        ∀ e : ι → Fin p.val,
          let Y := Δ.map (specialize (K.C.reduced_root m) e)
          Yᴴ = -Y ∧ Y.map (K.C.residue hm) = 0 ∧
            RelativeTwist.Presents E p 0 (raise p (γ e)) (model p K) m Y := by
  simp only [SwitchInput.Matrices, presents_iff]

end ECPoints.RelativeTwist.Prime

#print axioms ECPoints.RelativeTwist.Prime.matrices_iff
#print axioms ECPoints.RelativeTwist.Prime.presents_reindex
#print axioms ECPoints.RelativeTwist.Prime.bounded_iff
