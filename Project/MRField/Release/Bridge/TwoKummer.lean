module
public import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Kummer
import OAI.NumberTheory.Transcendence.Arith.CFT.Globalize
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI.NumberTheory.Transcendence.Arith.LocalCoh.Kummer
   Apache License 2.0. Modified here to separate the coefficient prime
   from the residue characteristic of the local field. -/

@[expose] public noncomputable section
namespace ECPoints.Local
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Module Representation Function IntermediateField Topology
open scoped Topology

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {G : Type} [Group G] [TopologicalSpace G]

/-- An open subgroup of the local Galois group at ℓ, with coefficients mod p. -/
structure FieldBase (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (G : Type) [Group G] [TopologicalSpace G] extends Base ℓ G

namespace FieldBase
open OAI.NumberTheory.Transcendence.Arith.LocalCoh.Base
variable (b : FieldBase p ℓ G)

def deg := if p = ℓ then b.toBase.deg else 0

def cyc (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] : GQp ℓ →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qpbar ℓ) p).comp (MulSemiringAction.toRingAut _ _)

def w := ((Units.map PadicInt.toZMod.toMonoidHom).comp (cyc p ℓ)).comp b.σ

def T := line b.w

lemma lc_w : IsLocallyConstant b.w :=
  IsLocallyConstant.desc _ Units.val
    ((lc_toZMod p).comp_continuous (Units.continuous_val.comp
      ((show Continuous (cyc p ℓ) from cyclotomicCharacter.continuous ..).comp b.op.continuous)))
    Units.val_injective

lemma lc_T : IsLocallyConstant b.T := lc_line b.lc_w

def sub (S : Subgroup G) (h : IsOpen (S : Set G)) : FieldBase p ℓ S :=
  ⟨b.toBase.sub S h⟩

lemma deg_sub (S : Subgroup G) (h) : (b.sub S h).deg = S.index * b.deg := by
  simp [deg,sub,Base.deg_sub,mul_ite]

def R := b.inc.range.comap (powMonoidHom p)

open Subgroup in
private lemma index_calc {A B : Type} [CommGroup A] [CommGroup B]
    (j : A →* B) (hj : Injective j)
    (n c : ℕ) (hs : Surjective (powMonoidHom (α := B) n))
    (h : (powMonoidHom (α := A) n).range.index =
      c * Nat.card (powMonoidHom (α := A) n).ker) :
    j.range.relIndex (j.range.comap (powMonoidHom n)) =
      c * Nat.card (powMonoidHom (α := B) n).ker := by
  let p := powMonoidHom (α := B) n
  let q := powMonoidHom (α := A) n
  let R := j.range.comap p
  have eq : p.comp j = j.comp q := MonoidHom.ext fun a => (map_pow j a n).symm
  have hμ : p.ker ≤ R := fun x hx => show p x ∈ j.range by rw [show p x = 1 from hx]; exact one_mem _
  have hr : j.range ≤ R := fun x hx => j.range.pow_mem hx n
  have f := relIndex_map_map p j.range R
  rw [sup_eq_left.mpr hμ, map_comap_eq_self_of_surjective hs,
      MonoidHom.map_range, eq, ← MonoidHom.map_range] at f
  have g := relIndex_map_map_of_injective q.range ⊤ hj
  rw [← MonoidHom.range_eq_map, relIndex_top_right] at g
  have e : p.ker.comap j = q.ker := by
    ext a
    change p (j a) = 1 ↔ q a = 1
    rw [← MonoidHom.comp_apply,eq,MonoidHom.comp_apply]
    exact (map_eq_one_iff j hj)
  have eqk := relIndex_map_map_of_injective ⊥ (p.ker.comap j) hj
  rw [Subgroup.map_bot,Subgroup.map_comap_eq,e, relIndex_bot_left,relIndex_bot_left] at eqk
  have eqp := relIndex_inf_mul_relIndex ⊥ j.range p.ker
  rw [bot_inf_eq,relIndex_bot_left,relIndex_bot_left,eqk] at eqp
  change j.range.relIndex R = c * Nat.card p.ker
  rw [← relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hr hμ),
    ← f,g,h,relIndex_sup_left,← eqp]
  ring

lemma surj_pow : Surjective (powMonoidHom (α := (Qpbar ℓ)ˣ) p) := by
  intro x
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq x.val (NeZero.pos p)
  have h : y ≠ 0 := by rintro rfl; exact x.ne_zero (e.symm.trans (zero_pow (NeZero.ne p)))
  exact ⟨Units.mk0 y h,Units.ext e⟩

lemma index_R : b.inc.range.relIndex b.R = p ^ (b.deg + 2) := by
  obtain ⟨F,_,h,_⟩ := CFT.globalize (ι ℓ) (H := b.σ.range) b.op.isOpen_range
    (A := Units ℤ) 1 (by simp)
  have e : b.K = localField F (ι ℓ) := by rw [K,h,fixedField_localGal]
  let v := pPlace F (ι ℓ)
  have deg' : b.toBase.deg = v.val.deg := by
    rw [← b.finrank_K,e,finrank_localField]
    rfl
  let u := Units.mapEquiv ((completionEquiv F (ι ℓ)).trans (equivOfEq e.symm)).toMulEquiv
  have t := index_calc (b.inc.comp u.toMonoidHom) (b.inj_inc.comp u.injective)
    p (p * p ^ b.deg) surj_pow (by
      have a := v.index_pow_range (NeZero.ne p)
      by_cases h : p = ℓ
      · subst ℓ
        simpa [deg,deg',padicValNat_self] using a
      · have he : padicValNat ℓ p = 0 := padicValNat.eq_zero_of_not_dvd
          (fun hd => h ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hd).symm)
        simpa [deg,h,he] using a)
  have hk : Nat.card (powMonoidHom (α := (Qpbar ℓ)ˣ) p).ker = p :=
    ((isPrimitiveRoot_tateRoot p).map_of_injective (ι ℓ).injective).card_rootsOfUnity
  rw [MonoidHom.range_comp,show u.toMonoidHom.range = ⊤ from MonoidHom.range_eq_top.mpr u.surjective,
    ← MonoidHom.range_eq_map,hk] at t
  rw [R,t,pow_add]; ring


open PadicInt
variable (p ℓ) in
private def expn (n : ℕ) : AddChar ℤ_[p] (Qpbar ℓ)ˣ where
  toFun x := root ℓ (p^n) (toZModPow n x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [AddChar.map_add_eq_mul]

variable (p ℓ) in
private lemma expn_eq (n) (x) : expn p ℓ n x = root ℓ (p^n) (toZModPow n x) := rfl

variable (p ℓ) in
private lemma continuous_expn (n) : Continuous (expn p ℓ n) :=
  (continuous_of_discreteTopology (f := root ℓ (p^n))).comp (continuous_toZModPow _)

variable (p ℓ) in
private lemma expn_one (x) : expn p ℓ 1 x = root ℓ p (toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq (continuous_expn p ℓ _) ((lc_toZMod p).comp _).continuous) fun i => ?_
  rw [expn_eq,map_natCast,map_natCast toZMod,pow_one]

private lemma act_expn (n) (g) (x) :
    b.act g (expn p ℓ n x) = expn p ℓ n ((cyc p ℓ (b.σ g)).val * x) := by
  rw [expn_eq,expn_eq,map_mul]
  apply Units.ext
  have cs {t : Qpbar ℓ} (ht : t ^ p ^ n = 1) :
      b.σ g t = t ^ (toZModPow n (cyc p ℓ (b.σ g)).val).val :=
    cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ (b.σ g)) _ ht
  rw [act_val, cs (show _ ^ p ^ n = 1 from congrArg Units.val (root_pow ℓ (p^n) _)),
    ← Units.val_pow_eq_pow_val, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]

lemma act_root (g) (x) :
    b.act g (root ℓ p x) = root ℓ p (b.T g x) := by
  have h := b.act_expn 1 g x.val
  rw [expn_one,map_natCast,ZMod.natCast_zmod_val,expn_one,map_mul,map_natCast toZMod,
    ZMod.natCast_zmod_val] at h
  exact h

/-- A Kummer witness for a twisted cocycle. -/
def Wit (z : Z b.T) (α : (Qpbar ℓ)ˣ) : Prop :=
  ∀ g, root ℓ p (z.val g) = b.act g α / α

lemma witness [IsTopologicalGroup G] (z : Z b.T) : ∃ α, b.Wit z α :=
  b.h90 (z.prop.1.comp (root ℓ p)) (fun g h => by
    rw [z.prop.2,AddChar.map_add_eq_mul,← b.act_root])

variable {b} in
lemma Wit.mem {z α} (h : b.Wit z α) : α ∈ b.R :=
  (b.range_inc (x := α ^ p)).mpr fun g => by
    rw [← div_eq_one,map_pow,← div_pow,← h g,root_pow]

lemma exists_wit {α} (ha : α ∈ b.R) : ∃ z, b.Wit z α := by
  have e (g) : (b.act g α / α) ^ p = 1 := by
    rw [div_pow,← map_pow,div_eq_one]
    exact b.range_inc.mp ha g
  choose z hz using fun g => exists_root ℓ _ (e g)
  refine ⟨⟨z, .desc _ _ ?_ (inj_root ℓ p), fun g h => ?_⟩,hz⟩
  · simp_rw [Function.comp_def,hz]
    exact (b.lc_act α).comp (· / α)
  · apply inj_root ℓ p
    rw [hz, AddChar.map_add_eq_mul, ← b.act_root,hz,hz,map_div,map_mul,
      MulAut.mul_apply,div_mul_div_cancel]

variable {b}

lemma Wit.unique {z y α} (h : b.Wit z α) (h' : b.Wit y α) :
    z = y :=
  Subtype.ext (funext fun g => inj_root ℓ p ((h g).trans (h' g).symm))

lemma Wit.mul {z y α β} (h : b.Wit z α) (h' : b.Wit y β) :
    b.Wit (z+y) (α*β) := by
  intro g
  change root ℓ p (_+_) = _
  rw [AddChar.map_add_eq_mul,h g,h' g,map_mul,div_mul_div_comm]

variable (b)

lemma zero_wit {α} : b.Wit 0 α ↔ α ∈ b.inc.range := by
  rw [Wit,b.range_inc]
  refine forall_congr' fun g => ?_
  rw [eq_comm]
  simp [div_eq_one]

open Multiplicative

def kum : b.R →* Multiplicative (Z b.T) where
  toFun x := ofAdd (b.exists_wit x.prop).choose
  map_one' := congrArg ofAdd <| (b.exists_wit (one_mem _)).choose_spec.unique
    (b.zero_wit.mpr (one_mem _))
  map_mul' x y :=
    congrArg ofAdd <| (b.exists_wit (x*y).prop).choose_spec.unique
      ((b.exists_wit x.prop).choose_spec.mul (b.exists_wit y.prop).choose_spec)

lemma kum_wit (x) : b.Wit (b.kum x).toAdd x :=
  (b.exists_wit x.prop).choose_spec

lemma ker_kum : b.kum.ker = b.inc.range.subgroupOf b.R := by
  ext x
  change (b.kum x).toAdd = 0 ↔ x.val ∈ b.inc.range
  rw [← b.zero_wit]
  exact ⟨fun h => h ▸ b.kum_wit x, (b.kum_wit x).unique⟩

variable [IsTopologicalGroup G]

lemma surj_kum : Surjective b.kum := by
  intro z
  obtain ⟨α,h⟩ := b.witness z.toAdd
  exact ⟨⟨α,h.mem⟩, toAdd.injective ((b.kum_wit _).unique h)⟩

lemma card_Z : Nat.card (Z b.T) = p ^ (b.deg + 2) := by
  have e := Subgroup.index_comap_of_surjective ⊥ b.surj_kum
  rw [MonoidHom.comap_bot,b.ker_kum,Subgroup.index_bot] at e
  exact e.symm.trans b.index_R

instance : Finite (Z b.T) :=
  (Nat.card_pos_iff.mp (by rw [b.card_Z]; exact pow_pos (NeZero.pos p) _)).2

lemma dim_Z : finrank (ZMod p) (Z b.T) = b.deg + 2 := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  dsimp only
  rw [← b.card_Z, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

end FieldBase
end ECPoints.Local
