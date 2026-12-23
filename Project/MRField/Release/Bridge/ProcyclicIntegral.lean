import MRField.Release.Bridge.ProcyclicHilbert

/-!
# Integrating a norm-one family on the cyclic quotient

The discrete difference of a shifted table has total zero. Its unit
witness therefore has product in K. Divide the witness by a chosen
p-th root of this product and take a cyclic antiderivative. This avoids
any need for a primitive p-th root in K or for a carry calculation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ECPoints.Global.Procyclic.Relative
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [NeZero p]

/-- Cyclic antiderivative of a product-one family. -/
theorem integrate {M : Type} [CommGroup M] (β : ZMod p → M)
    (one : (∏ i, β i) = 1) :
    ∃ d : ZMod p → M, ∀ i, d (i+1) = d i * β i := by
  let j : Fin p ≃ ZMod p := {
    toFun i := i.val
    invFun i := ⟨i.val,i.val_lt⟩
    left_inv i := Fin.ext (by simp only [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
    right_inv i := ZMod.natCast_zmod_val i }
  let P (m : ℕ) := ∏ i ∈ Finset.range m, β i
  have hP : P p = 1 := by
    rw [← one]
    dsimp only [P]
    rw [Finset.prod_range]
    exact Fintype.prod_equiv j _ _ fun _ => rfl
  refine ⟨fun i => P i.val, fun i => ?_⟩
  have e : P (i.val+1) = P i.val * β i := by
    dsimp only [P]
    rw [Finset.prod_range_succ,ZMod.natCast_zmod_val]
  change P (i+1).val = P i.val * β i
  rw [← e]
  have h : (i+1).val = (i.val+1) % p := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h]
  rcases (Nat.succ_le_of_lt i.val_lt).eq_or_lt with he | ht
  · change i.val + 1 = p at he
    rw [he,Nat.mod_self,hP]
    simp [P]
  · rw [Nat.mod_eq_of_lt ht]

theorem diff_product {G : Type} (x : G → ZMod p → ZMod p) (g : G) :
    (∏ i, rootChar p (diff x g i)) = 1 := by
  simp only [diff,AddChar.map_sub_eq_div,Finset.prod_div_distrib]
  have e : (∏ i, rootChar p (x g (i+1))) = ∏ i, rootChar p (x g i) :=
    Equiv.prod_comp (Equiv.addRight 1) (fun i => rootChar p (x g i))
  rw [e,div_self']

variable [NumberField K] {y : GK K →* Multiplicative (ZMod p)}

theorem invariant_unit {v : qbarˣ} (hv : ∀ g : GK K, spinK K g v = v) :
    ∃ a : Kˣ, inclQbar K a.val = v.val := by
  have h : (v.val : ℂ) ∈ K :=
    (forall_GK_apply_eq_iff K).mp fun g hg => congrArg Units.val (hv ⟨g,hg⟩)
  let x : K := ⟨_,h⟩
  have hx : inclQbar K x = v.val := rfl
  have ne : x ≠ 0 := by
    intro e
    exact v.ne_zero (hx.symm.trans (by rw [e,map_zero]))
  exact ⟨Units.mk0 x ne,hx⟩

theorem ground_product {x : GK K → ZMod p → ZMod p} {α : ZMod p → qbarˣ}
    (he : ∀ g i, rootChar p (diff x g i) = spinK K g (α i) / α (i + index y g)) :
    ∃ a : Kˣ, inclQbar K a.val = (∏ i, α i).val := by
  apply invariant_unit
  intro g
  have e := diff_product x g
  simp only [he,Finset.prod_div_distrib,← map_prod] at e
  rw [show (∏ i, α (i + index y g)) = ∏ i, α i from
    Equiv.prod_comp (Equiv.addRight _) α,div_eq_one] at e
  exact e

def rootUnit (p : ℕ) [NeZero p] (a : Kˣ) : qbarˣ :=
  Units.mk0 (CFT.Kummer.root p a) (CFT.Kummer.root_ne a)

theorem rootUnit_pow (a : Kˣ) :
    (rootUnit p a ^ p).val = inclQbar K a.val := by
  rw [Units.val_pow_eq_pow_val]
  exact CFT.Kummer.root_pow a

theorem rootUnit_ratio (a : Kˣ) (g : GK K) :
    rootChar p (Kummer.cocycle p a g) = spinK K g (rootUnit p a) / rootUnit p a :=
  Units.ext (Kummer.char_eq p a g)


/-- Relative multiplicative coboundary for the action on the quotient. -/
def ratio (y : GK K →* Multiplicative (ZMod p)) (d : ZMod p → qbarˣ)
    (g : GK K) (i : ZMod p) : qbarˣ :=
  spinK K g (d i) / d (i + index y g)

theorem integrate_units {x : GK K → ZMod p → ZMod p} {α : ZMod p → qbarˣ}
    (he : ∀ g i, rootChar p (diff x g i) = spinK K g (α i) / α (i + index y g)) :
    ∃ (a : Kˣ) (d : ZMod p → qbarˣ), ∀ g i,
      ratio y d g (i+1) / ratio y d g i =
        rootChar p (diff x g i - Kummer.cocycle p a g) := by
  obtain ⟨a,ha⟩ := ground_product he
  have prod : (∏ i, α i / rootUnit p a) = 1 := by
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,ZMod.card,div_eq_one]
    exact Units.ext (ha.symm.trans (rootUnit_pow a).symm)
  obtain ⟨d,hd⟩ := integrate _ prod
  refine ⟨a,d,fun g i => ?_⟩
  rw [AddChar.map_sub_eq_div,he,rootUnit_ratio,ratio,ratio,add_right_comm i 1,hd,hd,
    map_mul,map_div]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

end ECPoints.Global.Procyclic.Relative
#print axioms ECPoints.Global.Procyclic.Relative.integrate
#print axioms ECPoints.Global.Procyclic.Relative.integrate_units
