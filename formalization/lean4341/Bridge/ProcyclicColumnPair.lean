import Bridge.ProcyclicChart
import Bridge.TupleFrame

/-!
# The actual signed columns pair primitively

At each finite precision the two columns of the restricted Tate tower
become a basis of the full local torsion. This fixes the normalization
of the two columns before applying the local Weil pairing.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 150000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart TupleLevel
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Module Function Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (q : Nat.Primes) (m : ℕ)

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "jQ" => Rat.castHom (QL q)
local notation "N" => p.val ^ m
local notation "T" => tor (Curve.localGeom E q) (N)

noncomputable def localColumn (i : Two) : T :=
  ⟨localPoint E q s ((D₀).tower.t m ((D₀).basis (Pi.single i 1))),
    AddMonoidHom.mem_ker.mpr (by
      erw [AddMonoid.End.natCast_apply,← map_nsmul]
      refine (congrArg (localPoint E q s) ?_).trans (map_zero _)
      apply Subtype.ext
      exact (Tate.power E p m _).symm.trans
        ((lift_phi_pow E p hp good m _).symm.trans
          (congrArg Subtype.val ((D₀).tower.killed m _))))⟩

local notation "x₀" => localColumn E p hp good q m
local notation "u₀" => toTorsion E (N) (jQ)


/-- A relation between localized columns is already a relation in the
ordinary Tate tower. The full kernel at level m is exactly p^m times the
integral lattice. -/
theorem column_relation (z : Two → ZMod (N))
    (h : (Fintype.linearCombination (ZMod (N)) (fun i => (u₀) ((x₀) i))) z = 0) :
    z = 0 := by
  have hm : ∑ i, (z i).val • (x₀) i = 0 := by
    apply (toTorsion_bijective E (N) (jQ)).1
    rw [map_zero, map_sum]
    rw [Fintype.linearCombination_apply] at h
    simpa only [map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod (N)),ZMod.natCast_zmod_val] using h
  let a : Two → ℤ_[p] := fun i => (z i).val
  have hz : (D₀).tower.t m ((D₀).basis a) = 0 := by
    have inj : Injective (localPoint E q s) :=
      (Pt.act_injective (A := E) (North.via q)).comp Subtype.val_injective
    apply inj
    have ha := (Pi.basisFun ℤ_[p] Two).sum_repr a
    simp only [Pi.basisFun_repr,Pi.basisFun_apply] at ha
    rw [← ha,map_zero,map_sum,map_sum,map_sum]
    simpa only [a,Nat.cast_smul_eq_nsmul,map_nsmul,Fin.sum_univ_two,AddSubgroup.coe_add,AddSubgroup.coe_nsmul,
      AddSubgroup.coe_zero,localColumn] using congrArg Subtype.val hm
  obtain ⟨w,hw⟩ := ((D₀).tower.kernel m _).mp hz
  have he := congrArg (D₀).basis.symm hw
  rw [LinearEquiv.symm_apply_apply,map_smul] at he
  funext i
  have dvd : (p.val : ℤ_[p]) ^ m ∣ (a i) - 0 :=
    ⟨(D₀).basis.symm w i, (sub_zero _).trans (congrFun he i)⟩
  have hh := (Auto.residue_eq_iff p m (a i) 0).mpr dvd
  change z i = 0
  simpa only [a,map_natCast,ZMod.natCast_zmod_val,map_zero] using hh

theorem column_pair_all :
    IsPrimitiveRoot (symbol E (N) (jQ) ((x₀) 0) ((x₀) 1)).toMul (N) := by
  let x := fun i => (u₀) ((x₀) i)
  let f := Fintype.linearCombination (ZMod (N)) x
  have hc := EC.card_torsion (Theta.base E (jQ)) (n := N) (Nat.cast_ne_zero.mpr (NeZero.ne _))
  let := Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero 2 (NeZero.ne _))
  have bij : Bijective f := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,?_⟩
    · intro u v huv
      exact sub_eq_zero.mp (column_relation E p hp good q m (u-v)
        ((map_sub f _ _).trans (sub_eq_zero.mpr huv)))
    · rw [Nat.card_fun,Nat.card_zmod,hc,Nat.card_fin]
  let b := (Pi.basisFun (ZMod (N)) Two).map (LinearEquiv.ofBijective f bij)
  have hb (i : Two) : b i = x i := by
    rw [Basis.map_apply,Pi.basisFun_apply]
    change Fintype.linearCombination (ZMod (N)) x (Pi.single i 1) = x i
    simp [Fintype.linearCombination_apply,Pi.single_apply]
  have h : IsPrimitiveRoot (EC.wei (b 0) (b 1)) (N) := (weil_law _).primitive b
  rw [hb,hb] at h
  exact h

theorem column_pair (_hm : m ≠ 0) :
    IsPrimitiveRoot (symbol E (N) (jQ) ((x₀) 0) ((x₀) 1)).toMul (N) :=
  column_pair_all E p hp good q m

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.column_relation
#print axioms ECPoints.Global.NorthBridge.Signed.column_pair_all
#print axioms ECPoints.Global.NorthBridge.Signed.column_pair
