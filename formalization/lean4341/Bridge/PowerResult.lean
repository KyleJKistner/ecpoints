import Bridge.RelativeCertificate

/-!
# Finite simultaneous matrices for primitive relative tuples

The entries of each specialized matrix belong to the same finite
quotient. Its cokernel is the finite reduction of the contragredient
dual of the actual absolute Selmer group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200

namespace ECPoints.Global.NorthBridge.Higher
open OAI.NumberTheory.RankCircuits.XL
open Selmer Matrix Selmer.SwitchRing Selmer.SwitchRing.Frame

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) (a : ℕ)
    (K : Coef.Model p.val (p.val ^ (a+1)))
    {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "N" => p.val^(a+1)

def Matrices (β : (ι → Fin (N)) → Additive North.GQ →+ Fin (N)) {m : ℕ} (hm : 0 < m)
    (size : ℕ) : Prop :=
  ∃ Δ : Matrix (Fin size) (Fin size) (Frame.B K.C m ι),
    Δᴴ = -Δ ∧ Δ.map (Frame.ρ K.C hm ι) = 0 ∧
    ∀ e : ι → Fin (N),
      let Yₑ := Δ.map (specialize (K.C.reduced_root m) e)
      Yₑᴴ = -Yₑ ∧ Yₑ.map (K.C.residue hm) = 0 ∧
        RelativeTwist.Presents E p a (β e) K m Yₑ

theorem map_skew {size m : ℕ}
    (Δ : Matrix (Fin size) (Fin size) (Frame.B K.C m ι))
    (sk : Δᴴ = -Δ) (e : ι → Fin (N)) :
    (Δ.map (specialize (K.C.reduced_root m) e))ᴴ = -Δ.map (specialize (K.C.reduced_root m) e) := by
  ext i j
  rw [conjTranspose_apply,map_apply,← specialize_star _ _ (K.C.reduced_unitary m),
    ← conjTranspose_apply,sk,neg_apply,map_neg,neg_apply,map_apply]

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.Matrices
#print axioms ECPoints.Global.NorthBridge.Higher.map_skew
