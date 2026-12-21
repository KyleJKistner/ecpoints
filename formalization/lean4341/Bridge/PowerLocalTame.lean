import Bridge.PowerLocalTate

/-!
# Ramified characters force determinant one

At q ≠ p, continuous p-power characters kill wild inertia. Frobenius
conjugation then shows that the order of the projected inertia image
divides q-1. For a nonzero fixed vector and determinant one the square
of the residual Frobenius difference vanishes in any basis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
namespace ECPoints.PowerLocal
open Selmer Primitive Additive Filter
open OAI.NumberTheory.RankCircuits.XL North Gal
open scoped Matrix Topology Fin.CommRing

section Tame
variable (p q : Nat.Primes) (d : ℕ) (χ : Additive GQ →+ Fin (p.val^(d+1)))
  (lc : LC₁ (𝓝) (fun g => χ (ofMul g))) (hne : q ≠ p)
local notation "N" => p.val^(d+1)

include hne lc in
theorem wild_trivial (g : GLoc q) (hg : g ∈ wild q) :
    χ (ofMul (loc q g)) = 0 := by
  let b := χ (ofMul (loc q g))
  have lim := (continuous_loc q).continuousAt.tendsto.comp (wild_tendsto hg)
  obtain ⟨k,hk⟩ := (lim.eventually (lc (loc q 1))).exists
  have h : (q.val^k) • b = 0 := by
    change χ (ofMul (loc q (g^(q.val^k)))) = χ (ofMul (loc q 1)) at hk
    rw [map_pow,map_one] at hk
    change χ ((q.val^k) • ofMul (loc q g)) = χ 0 at hk
    rw [map_nsmul,map_zero] at hk
    exact hk
  have e : (b.val : Fin N) = b := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt b.isLt])
  have hd : N ∣ q.val^k * b.val := Fin.natCast_eq_zero.mp (by
    rw [Nat.cast_mul,e,← nsmul_eq_mul,h])
  have cop := (Nat.coprime_primes p.property q.property).mpr
    (show p.val ≠ q.val from fun e => hne (Subtype.ext e.symm))
  have he : N ∣ b.val := ((cop.pow_left _).pow_right _).dvd_of_dvd_mul_left hd
  exact e.symm.trans (Fin.natCast_eq_zero.mpr he)

include hne lc in
theorem tame_label (g : GLoc q) (hg : g ∈ inertia q) :
    N ∣ (q.val-1) * label q χ g := by
  let f := frob q
  have hw : (f*g*f⁻¹) / (g^q.val) ∈ wild q :=
    div_wild (Subgroup.Normal.conj_mem inferInstance g hg f) ((inertia q).pow_mem hg q.val)
      (fun n _ => ((froben_frob q).tame_conj hg n).trans (tame_pow hg n q.val).symm)
  have h := wild_trivial p q d χ lc hne _ hw
  let X := χ.comp (MonoidHom.toAdditive (loc q))
  change X ((ofMul f + ofMul g - ofMul f) - q.val • ofMul g) = 0 at h
  rw [map_sub,map_sub,map_add,map_nsmul,add_sub_cancel_left,sub_eq_zero] at h
  have hz : (q.val-1) • X (ofMul g) = 0 := by
    have he := h
    conv_rhs at he => lhs; rw [← Nat.sub_add_cancel q.property.pos]
    rw [add_smul,show Nat.succ 0 = 1 from rfl,one_smul] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  have e : (label q χ g : Fin N) = X (ofMul g) := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (show label q χ g < N from (X (ofMul g)).isLt)]
    rfl
  exact Fin.natCast_eq_zero.mp (by rw [Nat.cast_mul,e,← nsmul_eq_mul,hz])

variable {r : ℕ} (hr : r ≤ d)
  (card : Nat.card (projectedInertia q χ) = p.val^(d+1-r))

include hne lc hr card in
theorem inertia_order_dvd : p.val^(d+1-r) ∣ q.val-1 := by
  have he : N = p.val^r * p.val^(d+1-r) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have hs := Nat.pow_lt_pow_right p.property.one_lt (show r < d+1 by omega)
  obtain ⟨τ,hτ,hl⟩ := (inertia_labels q χ he (pow_pos p.property.pos _) hs card).2
  have h := tame_label p q d χ lc hne τ hτ
  rw [hl,mul_comm (q.val-1)] at h
  conv_lhs at h => rw [he]
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos p.property.pos _) h

include hne lc hr card in
theorem determinant_one (E : WeierstrassCurve ℚ) [E.IsElliptic] {f : GLoc q} (hf : Froben q f) :
    ((Tate.rep E p).bar.rho (loc q f)).det = 1 := by
  have hd : p.val ∣ q.val-1 := dvd_trans (dvd_pow_self _ (by omega))
    (inertia_order_dvd p q d χ lc hne hr card)
  rw [GRes.det_rho,cycl₁_val,hf.cycl_action hne.symm,map_natCast]
  rw [← Nat.modEq_iff_dvd' q.property.pos,← ZMod.natCast_eq_natCast_iff,Nat.cast_one] at hd
  exact hd.symm

end Tame

theorem square_zero {k : Type*} [Field k] (A : Matrix (Fin 2) (Fin 2) k) (det : A.det = 1)
    (fixed : ∃ v, v ≠ 0 ∧ A *ᵥ v = v) :
    (A-1)*(A-1) = 0 := by
  obtain ⟨v,hv,he⟩ := fixed
  have hd : (A-1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v,hv,by rw [Matrix.sub_mulVec,Matrix.one_mulVec,he,sub_self]⟩
  rw [Matrix.det_fin_two] at hd det
  simp only [Matrix.sub_apply,Matrix.one_apply,Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,
    ↓reduceIte,sub_zero] at hd
  have tr : A 0 0 + A 1 1 = 2 := by linear_combination det - hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · linear_combination A 0 0 * tr - det
  · linear_combination A 0 1 * tr
  · linear_combination A 1 0 * tr
  · linear_combination A 1 1 * tr - det

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.inertia_order_dvd
#print axioms ECPoints.PowerLocal.determinant_one
#print axioms ECPoints.PowerLocal.square_zero
