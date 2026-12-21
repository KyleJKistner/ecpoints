import Bridge.ProcyclicPowerDeckResidues

/-!
# Exact order of the geometric rotation

A two-entry primitive tuple separates every nontrivial shift of the
index set. A point not killed by two also detects the sign at p = 2.
The assertion is on geometric points. Individual Selmer groups can
have nonfaithful actions, for example if they vanish.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7300

namespace ECPoints.Global.RelativeVariety.Residues
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open scoped Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))} (D : Model E p k α)
local notation "F" => Fin (p.val ^ (k+1))
local notation "Z" => ZMod (p.val ^ (k+1))
local notation "P" => SAV.AbVar.Point (variety E) (AlgebraicClosure ℚ)
local notation "A" => SAV.AbVar.Point (Model.variety D) (AlgebraicClosure ℚ)
local notation "e₀" => Curve.points E (AlgebraicClosure ℚ)

open OAI.NumberTheory.RankCircuits.XL.Reef

theorem exists_ne_neg (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ y : Tate.Geom E, y ≠ 0 ∧ y ≠ -y := by
  let p₂ : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨u,hu⟩ := exists_ne (0 : Leaf p₂)
  let r := Tate.grid E p₂
  have ne : r.residue u ≠ 0 := fun e => hu (r.residue_injective (e.trans (map_zero _).symm))
  obtain ⟨y,hy⟩ := Tate.divisible E p₂ (r.residue u)
  have hn : y+y ≠ 0 := by
    change 2 • y = r.residue u at hy
    rw [two_smul] at hy
    exact hy.symm ▸ ne
  exact ⟨y,fun e => hn (by rw [e,add_zero]),fun e => hn (eq_neg_iff_add_eq_zero.mp e)⟩

lemma separates :
    ∃ x : A, ∀ i : F, i ≠ 0 → (D.globalPoints x).val i ≠ (D.globalPoints x).val 0 := by
  obtain ⟨y,hy,hn⟩ := exists_ne_neg E
  let f : (F) → Tate.Geom E := Pi.single 0 y
  have hs : ((p.val ^ k : ℕ) : F) ≠ 0 := by
    rw [Ne,Fin.natCast_eq_zero]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos p.property.pos k) (by
      rw [pow_succ]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left p.property.one_lt (pow_pos p.property.pos k))
  have h := step_mem (pow_succ p.val k) f
  obtain ⟨x,hx⟩ := D.globalPoints.surjective ⟨_,h⟩
  refine ⟨x,fun i hi => ?_⟩
  rw [hx]
  change f (i + (p.val ^ k : ℕ)) - f i ≠ f (0 + (p.val ^ k : ℕ)) - f 0
  unfold f
  rw [zero_add,Pi.single_eq_of_ne hs,Pi.single_eq_same,Pi.single_eq_of_ne hi,
    sub_zero,zero_sub]
  by_cases h0 : i + (p.val ^ k : ℕ) = 0
  · rw [h0,Pi.single_eq_same]
    exact hn
  · rw [Pi.single_eq_of_ne h0]
    exact (neg_ne_zero.mpr hy).symm


theorem deckPerm_order : orderOf (deckPerm D) = p.val ^ (k+1) := by
  apply (orderOf_eq_iff (pow_pos p.property.pos (k+1))).mpr
  constructor
  · apply Equiv.ext
    intro x
    apply label_inj D
    funext i
    change label D ((deckPerm D ^ (p.val ^ (k+1))) x) i = label D x i
    rw [turn_pow_label,ZMod.natCast_self,add_zero]
  · intro m hm hp he
    obtain ⟨x,hx⟩ := separates D
    have ne : (m : F) ≠ 0 := mt Fin.natCast_eq_zero.mp (Nat.not_dvd_of_pos_of_lt hp hm)
    apply hx m ne
    rw [← label_at,← label_at,map_zero,map_natCast]
    have e := turn_pow_label D m x 0
    rw [he,zero_add] at e
    exact congrArg (e₀) e.symm


open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

theorem on_sections (m : ℕ) (x : A) :
    D.image.sections QB ((deckPerm D ^ m) x) =
      Sec.map (D.image.rotation ^ m) (D.image.sections QB x) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,CategoryTheory.End.one_def,Sec.map_id]
    rfl
  | succ m ih =>
    rw [pow_succ' (deckPerm D) m,pow_succ' D.image.rotation m,
      CategoryTheory.End.mul_def,Sec.map_comp,← ih]
    let y := (deckPerm D ^ m) x
    have h : (deckPerm D) y = D.image.onPoints QB y := (D.image.deck_point y).symm
    change D.image.sections QB ((deckPerm D) y) = _
    rw [h]
    exact (D.image.sections QB).apply_symm_apply (Sec.map D.image.rotation (D.image.sections QB y))

theorem geometric_order : orderOf D.image.rotation = p.val ^ (k+1) := by
  apply (orderOf_eq_iff (pow_pos p.property.pos (k+1))).mpr
  refine ⟨D.image.rotation_pow,?_⟩
  intro m hm hp he
  apply ((orderOf_eq_iff (pow_pos p.property.pos (k+1))).mp (deckPerm_order D)).2 m hm hp
  apply Equiv.ext
  intro x
  apply (D.image.sections QB).injective
  rw [on_sections,he,CategoryTheory.End.one_def,Sec.map_id]
  rfl

end ECPoints.Global.RelativeVariety.Residues

#print axioms ECPoints.Global.RelativeVariety.Residues.separates
#print axioms ECPoints.Global.RelativeVariety.Residues.deckPerm_order
#print axioms ECPoints.Global.RelativeVariety.Residues.on_sections
#print axioms ECPoints.Global.RelativeVariety.Residues.geometric_order
