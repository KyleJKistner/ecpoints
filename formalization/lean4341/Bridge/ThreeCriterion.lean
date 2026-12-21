import Bridge.CommonCubic

/-!
# A cubic image criterion and an explicit example

An elliptic curve with no rational root of the quartic and with
noncube discriminant has full mod-three image. This uses the
resolvent, the projective line criterion and the earlier shear
generation theorem. No database or externally supplied Galois
group claim is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
open ECPoints.SilentThree
namespace ECPoints.Curve.Record.Kummer.Resolvent
set_option synthInstance.maxSize 4096
open scoped Classical


variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem image_order (hd : ¬ ∃ q : ℚ, E.Δ = q^3) :
    3 ∣ Nat.card (residual E three).asGroupHom.range := by
  have hw : w E ∉ cut (level three 0) := by
    intro hw
    have hf (g : GQ) : g (w E * conjInf (w E)) = w E * conjInf (w E) := by
      let z := g (w E) / w E
      have hz : z^3 = 1 := by
        unfold z
        rw [div_pow,← map_pow,w_pow,map_ratCast,div_self
          ((Rat.cast_ne_zero (α := QB)).mpr E.isUnit_Δ.ne_zero)]
      have hn : z ≠ 0 := by
        intro h
        rw [h,zero_pow (by decide)] at hz
        exact zero_ne_one hz
      have he : g (w E) = z * w E := (div_mul_cancel₀ _ (w_ne_zero E)).symm
      rw [map_mul,commute_at _ hw g conjInf,he,map_mul,conjugate_root (by decide) hz,
        mul_mul_mul_comm,mul_inv_cancel₀ hn,one_mul]
    obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := ℚ) (w E * conjInf (w E))).mpr hf
    have he : q^3 = E.Δ^2 := by
      apply (algebraMap ℚ QB).injective
      rw [map_pow,hq,mul_pow,← map_pow,w_pow,map_ratCast,map_pow,pow_two]
      rfl
    apply hd
    refine ⟨E.Δ / q,?_⟩
    rw [div_pow,he,pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ E.isUnit_Δ.ne_zero)]
  have hex : ∃ g : BaseGal three 0, g.val (w E) ≠ w E := by
    by_contra! h
    apply hw
    rw [← InfiniteGalois.fixedField_fixingSubgroup (cut (level three 0))]
    exact (mem_fixedField_iff _ _).mpr (fun g hg => h ⟨g,hg⟩)
  obtain ⟨g,hg⟩ := hex
  let z := g.val (w E) / w E
  have hz : z^3 = 1 := by
    unfold z
    rw [div_pow,← map_pow,w_pow,map_ratCast,div_self
      ((Rat.cast_ne_zero (α := QB)).mpr E.isUnit_Δ.ne_zero)]
  have hn : z ≠ 1 := fun he => hg ((div_eq_one_iff_eq (w_ne_zero E)).mp he)
  have hgz := (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property z
    (level_roots three 0 1 le_rfl _ hz)
  have hi (i : ℕ) : (g.val^i) (w E) = z^i * w E := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero,one_mul]
      rfl
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,hgz,pow_succ z,mul_assoc]
      exact congrArg (z^i * ·) (div_mul_cancel₀ _ (w_ne_zero E)).symm
  let r := (residual E three).asGroupHom
  let N := Nat.card r.range
  have hmem : g.val ^ N ∈ r.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_pow]
    exact congrArg Subtype.val (pow_card_eq_one' (x := r.rangeRestrict g.val))
  have hfix := (mem_fixedField_iff _ _).mp (w_mem E) _ hmem
  have hzN : z^N = 1 := mul_right_cancel₀ (w_ne_zero E)
    (((hi N).symm.trans hfix).trans (one_mul _).symm)
  have h3 := orderOf_eq_prime hz hn
  exact h3 ▸ orderOf_dvd_of_pow_eq_one hzN


theorem span_two : ∀ v w : LineVector, v ≠ 0 → w ≠ 0 → w ≠ v → w ≠ -v →
    ∀ t : LineVector, ∃ a b : F, t = a • v + b • w := by
  decide +kernel

omit [E.IsElliptic] in
theorem psi_spread (x : ℚ) : psi (spread E QB) (x : QB) = ((psi E x : ℚ) : QB) := by
  unfold psi spread
  rw [WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆,WeierstrassCurve.map_b₈]
  push_cast
  rfl

theorem no_line (hx : ∀ q : ℚ, psi E q ≠ 0) {v : LineVector} (hv : v ≠ 0) :
    ∃ g : GQ, residual E three g v ≠ v ∧ residual E three g v ≠ -v := by
  by_contra h
  have hfix (g : GQ) : g (X E v) = X E v := by
    rw [x_action]
    change X E (residual E three g v) = X E v
    by_cases he : residual E three g v = v
    · rw [he]
    · have he' : residual E three g v = -v := by
        by_contra hne
        exact h ⟨g,he,hne⟩
      rw [he',x_neg]
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ) (X E v)).mpr hfix
  change (q : QB) = X E v at hq
  apply hx q
  apply (Rat.cast_injective (α := QB))
  rw [← psi_spread,hq,x_root E hv,Rat.cast_zero]

theorem simple (hx : ∀ q : ℚ, psi E q ≠ 0) : (residual E three).IsIrreducible := by
  let _ : Nontrivial (Subrepresentation (residual E three)) := by
    refine ⟨⊥,⊤,fun he => ?_⟩
    have he' := congrArg Subrepresentation.toSubmodule he
    exact bot_ne_top (α := Submodule (ZMod three) (Leaf three)) he'
  apply IsSimpleOrder.mk
  intro S
  by_cases h : S = ⊥
  · exact Or.inl h
  have hS : S.toSubmodule ≠ ⊥ := fun he => h (Subrepresentation.ext he)
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨g,hg,hg'⟩ := no_line E hx hv'
  have hw := S.apply_mem_toSubmodule g hv
  have hw' : residual E three g v ≠ 0 := by
    intro he
    apply hv'
    have h' := congrArg (residual E three g⁻¹) he
    rw [map_zero,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one] at h'
    exact h'
  apply Or.inr
  apply Subrepresentation.ext
  apply top_unique
  intro t _
  obtain ⟨i,j,hij⟩ := span_two v _ hv' hw' hg hg' t
  rw [hij]
  exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem i hv) (S.toSubmodule.smul_mem j hw)

theorem full (hx : ∀ q : ℚ, psi E q ≠ 0) (hd : ¬ ∃ q : ℚ, E.Δ = q^3) :
    Function.Surjective (residual E three).asGroupHom :=
  residual_full E three (simple E hx) (image_order E hd)


theorem psi_factor (t : QB) :
    psi (spread E QB) t =
      3 * (t - X E a) * (t - X E b) * (t - X E c) * (t - X E d) := by
  obtain ⟨h2,h4,h6,h8⟩ := coeffs (spread E QB)
    (x_root E (v := a) (by decide +kernel)) (x_root E (v := b) (by decide +kernel))
    (x_root E (v := c) (by decide +kernel)) (x_root E (v := d) (by decide +kernel))
    (x_ne E (by decide +kernel)) (x_ne E (by decide +kernel)) (x_ne E (by decide +kernel))
    (x_ne E (by decide +kernel)) (x_ne E (by decide +kernel)) (x_ne E (by decide +kernel))
  rw [psi,h2,h4,h6,h8]
  ring

def U : M := ⟨!![0,-1;1,0], by rw [det_fin_two]; norm_num⟩

theorem no_root_of_full (hf : Function.Surjective (residual E three).asGroupHom)
    (q : ℚ) : psi E q ≠ 0 := by
  intro h
  have hz : psi (spread E QB) (q : QB) = 0 := by rw [psi_spread,h,Rat.cast_zero]
  have hmove (v : LineVector) (A : M) (hv : (q : QB) = X E v) :
      X E (A.val *ᵥ v) = X E v := by
    obtain ⟨g,hg⟩ := special_onto E three 0 le_rfl hf A
    have hm : (Tate.rep E three).bar.rho g.val = A.val := congrArg Subtype.val hg
    rw [← hm,← x_action,← hv,map_ratCast]
  have hneq (v v' : LineVector) (hn : v ≠ 0 ∧ v' ≠ 0 ∧ v ≠ v' ∧ v ≠ -v')
      (A : M) (he : A.val *ᵥ v = v' ∨ A.val *ᵥ v = -v') : (q : QB) ≠ X E v := by
    intro hv
    apply x_ne E (v := v) (w := v') hn
    have hh := hmove v A hv
    rcases he with he|he
    · rw [he] at hh
      exact hh.symm
    · rw [he,x_neg] at hh
      exact hh.symm
  have ha := hneq a b (by decide +kernel) U (by decide +kernel)
  have hb := hneq b c (by decide +kernel) T (by decide +kernel)
  have hc := hneq c d (by decide +kernel) T (by decide +kernel)
  have hd := hneq d b (by decide +kernel) T (by decide +kernel)
  rw [psi_factor] at hz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc)) (sub_ne_zero.mpr hd) hz

theorem full_iff : Function.Surjective (residual E three).asGroupHom ↔
    (∀ q : ℚ, psi E q ≠ 0) ∧ ¬ ∃ q : ℚ, E.Δ = q^3 :=
  ⟨fun hf => ⟨no_root_of_full E hf,discriminant_noncube E hf⟩,
   fun h => full E h.1 h.2⟩

#print axioms image_order
#print axioms simple
#print axioms full
#print axioms full_iff

end ECPoints.Curve.Record.Kummer.Resolvent
