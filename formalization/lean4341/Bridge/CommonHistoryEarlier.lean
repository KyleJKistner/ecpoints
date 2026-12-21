import Bridge.CommonHistoryConstant

/-!
# Arithmetic minimality and strictly earlier comparisons imply old vanishing
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 8100
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open ECPoints.Statement DualNumber TrivSqZeroExt
open ECPoints.Global.Prime.Excision
open scoped Classical

variable {p : Nat.Primes} {k d j l : ℕ} {I R : Type} [CommRing R] [Fintype I] [DecidableEq I]
  {Λ : Type} [Group Λ] (ψ : I → Additive Λ →+ Fin (p.val ^ (k+1)))
  (u : (Fin j × Fin l) ↪ I) (r : Fin j × Fin l → ℕ) (q : Fin j × Fin l)
  (V : ResidualMatrix p d) (ρ : R →+* ZMod p.val)

local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)
local notation "J" => oldArrayTest u q V ψ r
local notation "J₀" => arrayTest ψ u r q V

variable {A : Matrix (Fin d) (Fin d) (GroupRing R (Selmer.SwitchRing.Switches I (p.val^(k+1))))}
   (minimal : A.map (Selmer.SwitchRing.residue (Selmer.SwitchRing.Switches I (p.val^(k+1))) ρ) = 0)
   (hr : Function.Injective r)
   (past : ∀ z ∈ earlier r q, (oldArrayTest u z V ψ r).Holds ρ A)

include minimal hr past in
theorem earlier_coeff_zero (a b : Fin d) (T : Finset (Fin j × Fin l))
    (ht : T ⊆ earlier r q) (hj : T.card ≤ j-1) :
    squareCoeff (fun g => ρ (coeff (A a b) g))
      (fun g i c => switchPowers g (u (i,c))) T = 0 := by
  rcases T.eq_empty_or_nonempty with rfl|ht'
  · have hzero : ρ (∑ g, coeff (A a b) g * (1 : Γ →* R) g) = 0 :=
      congrFun (congrFun minimal a) b
    simpa only [squareCoeff, Finset.prod_empty, map_sum, MonoidHom.one_apply, mul_one] using hzero
  obtain ⟨z, hz, hsub⟩ := earlier_last r hr T ht'
  have previous : A.map (jetRead k ρ u (earlier r z) z) =
      Selmer.Pairing.deform 0 (jetTarget (earlier r z) z V) :=
    holds_of_prior (earlier r z) (arrayTest ψ u r z V)
      (jetSlot_kept u _ z p) (jetTarget_kept _ z V (earlier_fresh r z)) (past z (ht hz))
  have he := congrArg (fun M => (M a b).snd) previous
  simp only [Matrix.map_apply, jetRead_snd u _ z ρ _ (earlier_fresh r z),
    Selmer.Pairing.deform_snd, jetTarget, Matrix.of_apply] at he
  have hm := (Finset.card_erase_le (a := z) (s := T)).trans hj
  have hc := (polynomial_eq_iff _ _).mp he (T.erase z) hm
  have pick (f : Finset (Fin j × Fin l) → ZMod p.val) :
      stepCoeff (earlier r z) z f (T.erase z) = f T := by
    unfold stepCoeff
    rw [ite_eq_left hsub, Finset.insert_erase hz]
  rw [pick,pick] at hc
  rw [hc,columnCoeff]
  refine Finset.sum_eq_zero fun c _ => ite_eq_right ?_
  intro h
  have eq := congrArg Finset.card h
  rw [graph_card, Fintype.card_fin] at eq
  have hj₀ : 0 < j := Nat.zero_lt_of_lt q.1.isLt
  exact (Nat.ne_of_lt (lt_of_le_of_lt hj (Nat.sub_lt hj₀ Nat.one_pos))) eq

include minimal hr past in
theorem earlier_zero :
    A.map (Read.oldMap ρ (J).t (J).sq (J).order) = 0 := by
  let π := priorProjection (ZMod p.val) (j-1) (earlier r q)
  have eq := (J₀).map_read π (J) ρ (fun _ => rfl)
  apply Matrix.ext
  intro a b
  have h := jetRead_fst_zero (k := k) u (earlier r q) q ρ (A a b)
    (earlier_coeff_zero ψ u r q V ρ minimal hr past a b)
  have e := congrArg TrivSqZeroExt.fst (DFunLike.congr_fun eq (A a b))
  exact e.symm.trans ((congrArg π h).trans (map_zero π))

end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.earlier_coeff_zero
#print axioms ECPoints.Conductor.HaarFinite.earlier_zero
