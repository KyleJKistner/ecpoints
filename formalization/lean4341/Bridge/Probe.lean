import Bridge.Shear
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Finite.Basic

/-!
# Two partial restrictions detect plane-valued cocycles

For a two-dimensional representation over the prime field, choose a
nonzero vector e fixed by a Sylow p-subgroup of the image and a partner f.
Test a cocycle against each vector on its determinant-one stabilizer.
If both tests vanish, the cocycle is a coboundary. Arbitrary source groups
are allowed, including local absolute Galois groups.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ECPoints.Probe
open Selmer.Scalar ECPoints.ResidualImage
open scoped Classical

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "V" => (ZMod p × ZMod p)

def bracket (v w : V) : k := v.1*w.2 - v.2*w.1

theorem partner {e : V} (he : e ≠ 0) : ∃ f, bracket e f = 1 := by
  by_cases h : e.1 = 0
  · have h' : e.2 ≠ 0 := fun hz => he (Prod.ext h hz)
    exact ⟨(-(e.2)⁻¹,0),by simp [bracket,h,h']⟩
  · exact ⟨(0,(e.1)⁻¹),by simp [bracket,h]⟩

abbrev determinant : Plane k →* kˣ := LinearEquiv.det

theorem choose_line (ρ : G →* Plane k) :
    ∃ (H : Subgroup G) (e f : V), ¬ p ∣ H.index ∧ bracket e f = 1 ∧
      ∀ g ∈ H, ρ g e = e ∧ determinant (p := p) (ρ g) = 1 := by
  have : Finite ρ.range := finite_range ρ
  let P : Sylow p ρ.range := Classical.arbitrary _
  let L : P →* Plane k := ρ.range.subtype.comp (P : Subgroup ρ.range).subtype
  let : MulAction P V := MulAction.compHom V L
  have hcard : p ∣ Nat.card V := by
    rw [Nat.card_prod,Nat.card_zmod]
    exact dvd_mul_right _ _
  have hfix : (0 : V) ∈ MulAction.fixedPoints P V := fun g => (L g).map_zero
  obtain ⟨e,he,hn⟩ :=
    P.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hcard hfix
  obtain ⟨f,hf⟩ := partner (Ne.symm hn)
  refine ⟨(P : Subgroup ρ.range).comap ρ.rangeRestrict, e, f, ?_, hf, ?_⟩
  · rw [Subgroup.index_comap_of_surjective _ ρ.rangeRestrict_surjective]
    exact P.not_dvd_index
  · intro g hg
    let t : P := ⟨ρ.rangeRestrict g,hg⟩
    refine ⟨he t,?_⟩
    obtain ⟨a,ha⟩ := P.isPGroup' t
    have hd := congrArg ((determinant (p := p)).comp L) ha
    rw [map_pow,map_one] at hd
    apply Units.ext
    change ((determinant (p := p) (L t)) : k) = 1
    rw [← ZMod.pow_card_pow (n := a) (determinant (p := p) (L t) : k),← Units.val_pow_eq_pow_val]
    exact congrArg Units.val hd

/-- A fixed point for the affine cocycle action over a subgroup of
prime-to-p index averages to a fixed point over the entire group. -/
theorem average_module {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (ρ : G →* Module.End k W) (x : G → W)
    (coc : ∀ g h, x (g*h) = x g + ρ g (x h)) (H : Subgroup G) (hi : ¬ p ∣ H.index)
    (z : W) (hz : ∀ g ∈ H, x g = ρ g z - z) :
    ∃ v : W, ∀ g, x g = ρ g v - v := by
  have : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (fun h => hi (h ▸ dvd_zero _))
  let _ := Fintype.ofFinite (G ⧸ H)
  let M := (Fintype.card (G ⧸ H) : k)
  have hm : M ≠ 0 := by
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hi
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp hi
  let F (g : G) := ρ g z - x g
  have mul (g h : G) : F (g*h) = ρ g (F h) - x g := by
    simp only [F,coc,map_mul,Module.End.mul_apply,map_sub]
    abel
  choose r hr using (QuotientGroup.mk_surjective (s := H))
  let Y (a : G ⧸ H) := F (r a)
  have key (g : G) : Y (g : G ⧸ H) = F g := by
    let t := r (g : G ⧸ H)
    have h : g⁻¹*t ∈ H := QuotientGroup.eq.mp (hr _).symm
    have ht : F (g⁻¹*t) = z := by unfold F; rw [hz _ h]; abel
    have hf := mul g (g⁻¹*t)
    rw [mul_inv_cancel_left,ht] at hf
    exact hf
  let S := ∑ a, Y a
  refine ⟨M⁻¹ • S, fun g => ?_⟩
  have shift (a : G ⧸ H) :
      Y ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) a) = ρ g (Y a) - x g := by
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective a
    change Y ((g*h : G) : G ⧸ H) = _
    rw [key,key,mul]
  have hs : S = ρ g S - M • x g := by
    have he := Equiv.sum_comp (MulAction.toPerm g) Y
    simp_rw [shift] at he
    rw [Finset.sum_sub_distrib,← map_sum,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k] at he
    exact he.symm
  have he : ρ g S - S = M • x g := by
    rw [congrArg (ρ g S - ·) hs]
    abel
  rw [map_smul,← smul_sub,he,inv_smul_smul₀ hm]

theorem average (ρ : G →* Plane k) (x : G → V)
    (coc : ∀ g h, x (g*h) = x g + ρ g (x h)) (H : Subgroup G) (hi : ¬ p ∣ H.index)
    (z : V) (hz : ∀ g ∈ H, x g = ρ g z - z) :
    ∃ v : V, ∀ g, x g = ρ g v - v :=
  average_module (linearAction ρ) x coc H hi z hz

/-- An additive scalar function determined by another one on a group
has to be a scalar multiple because k is the prime field. -/
theorem proportional (a b : G → k) (ha : ∀ g h, a (g*h) = a g + a h)
    (hb : ∀ g h, b (g*h) = b g + b h)
    (ker : ∀ g, b g = 0 → a g = 0) : ∃ c : k, ∀ g, a g = c * b g := by
  by_cases zero : ∀ g, b g = 0
  · exact ⟨0, fun g => by rw [ker _ (zero g),zero_mul]⟩
  push Not at zero
  obtain ⟨t,ht⟩ := zero
  have pw (d : G → k) (hd : ∀ g h, d (g*h) = d g + d h) (n : ℕ) :
      d (t^n) = n * d t := by
    induction n with
    | zero =>
      have e := hd 1 1
      rw [mul_one] at e
      simp [show d 1 = 0 by exact (add_left_cancel (e.symm.trans (add_zero _).symm))]
    | succ n ih => rw [pow_succ,hd,ih,Nat.cast_succ,add_mul,one_mul]
  have eq (g h : G) (e : b g = b h) : a g = a h := by
    have he : b (h⁻¹*g) = 0 := by rw [hb,e,← hb,inv_mul_cancel]; simpa using pw b hb 0
    have hz := ha h (h⁻¹*g)
    rwa [mul_inv_cancel_left,ker _ he,add_zero] at hz
  refine ⟨a t / b t, fun g => ?_⟩
  let d := b g / b t
  have hd : b g = b (t^d.val) := by rw [pw b hb,ZMod.natCast_zmod_val]; exact (div_mul_cancel₀ _ ht).symm
  rw [eq _ _ hd,pw a ha,ZMod.natCast_zmod_val]
  unfold d
  ring

theorem collinear {e f x : V} (h : bracket e f = 1) (hx : bracket x e = 0) :
    x = bracket x f • e := by
  unfold bracket at *
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -x.1 * h - f.1 * hx
  · linear_combination -x.2 * h - f.2 * hx

def Vanish (ρ : G →* Plane k) (x : G → V) (e : V) : Prop :=
  ∀ g : G, ρ g e = e → determinant (p := p) (ρ g) = 1 → bracket (x g) e = 0

theorem on_subgroup (ρ : G →* Plane k) (x : G → V)
    (coc : ∀ g h, x (g*h) = x g + ρ g (x h)) (H : Subgroup G)
    {e f : V} (ef : bracket e f = 1)
    (fix : ∀ g ∈ H, ρ g e = e ∧ determinant (p := p) (ρ g) = 1)
    (xe : Vanish ρ x e) (xf : Vanish ρ x f) :
    ∃ v : V, ∀ g ∈ H, x g = ρ g v - v := by
  let a (g : H) := bracket (x g) f
  let b (g : H) := bracket (ρ g f - f) f
  have ha (g : H) : x g = a g • e :=
    collinear ef (xe _ (fix _ g.property).1 (fix _ g.property).2)
  have hb (g : H) : ρ g f - f = b g • e := by
    refine collinear ef ?_
    have h := area (ρ g) f e
    rw [(fix _ g.property).1,show LinearEquiv.det (ρ g) = 1 from (fix _ g.property).2,
      Units.val_one,one_mul] at h
    simp only [bracket,Prod.fst_sub,Prod.snd_sub]
    linear_combination h
  have line (t : k) : bracket (t • e) f = t := by
    simp only [bracket,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold bracket at ef
    linear_combination t * ef
  have hadd (g h : H) : a (g*h) = a g + a h := by
    change bracket (x (g.val*h.val)) f = _
    rw [coc,ha g,ha h,map_smul,(fix _ g.property).1,← add_smul,line]
  have hmul (g h : H) : b (g*h) = b g + b h := by
    have hs : ρ (g.val*h.val) f - f = ρ g f - f + ρ g (ρ h f - f) := by
      rw [map_mul,LinearEquiv.mul_apply,map_sub]
      abel
    change bracket (ρ (g.val*h.val) f - f) f = _
    rw [hs,hb g,hb h,map_smul,(fix _ g.property).1,← add_smul,line]
  have hk (g : H) (h : b g = 0) : a g = 0 := by
    have he := hb g
    rw [h,zero_smul,sub_eq_zero] at he
    exact xf _ he (fix _ g.property).2
  obtain ⟨c,hc⟩ := proportional a b hadd hmul hk
  refine ⟨c • f, fun g hg => ?_⟩
  let t : H := ⟨g,hg⟩
  rw [ha t,hc,map_smul,← smul_sub,hb t,mul_smul]

theorem detect (ρ : G →* Plane k) :
    ∃ e f : V, bracket e f = 1 ∧
      ∀ x : G → V, (∀ g h, x (g*h) = x g + ρ g (x h)) →
        Vanish ρ x e → Vanish ρ x f → ∃ v, ∀ g, x g = ρ g v - v := by
  obtain ⟨H,e,f,hi,ef,fix⟩ := choose_line ρ
  refine ⟨e,f,ef,fun x coc he hf => ?_⟩
  obtain ⟨v,hv⟩ := on_subgroup ρ x coc H ef fix he hf
  exact average ρ x coc H hi v hv

end ECPoints.Probe
#print axioms ECPoints.Probe.detect
