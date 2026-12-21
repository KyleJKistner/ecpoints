import Selmer.Inflation
import Selmer.Primitive

/-!
# Enlarging the local cochain quotients without changing the global group

The global recording group and the finite local records need not detect
the unramified character sending arithmetic Frobenius to one. At each
finite place take the joint image of its local record and this character.
Density of nonnegative Frobenius powers modulo inertia is imposed on the
absolute local group. The finite images inherit genuine generation.
The inertia subgroup is unchanged up to isomorphism. We also descend
arbitrary additive characters modulo their unramified parts, so old
inertia tests survive enlargement even without a choice of tame generators.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.LocalQuotient
open Primitive Filter Boundary OldPrimes Inflation

variable {Γ S : Type*} [Group Γ] {R H : Type} [CommRing R] [Group H]

/-- D can be the absolute local group. π is its existing finite record.
The density input refers to neighbourhoods in D, not abstract generation. -/
structure Source (R H : Type) [CommRing R] [Group H] (I : Subgroup H) (F : H) where
  D : Type
  [grp : Group D]
  N : D → Filter D
  inertia : Subgroup D
  fr : D
  dense : ∀ g : D, ∀ U ∈ N g, ∃ (n : ℕ) (a : D), a ∈ inertia ∧ fr ^ n * a ∈ U
  π : D →* H
  onto : Function.Surjective π
  continuous : LC₁ N π
  image : inertia.map π = I
  frob : π fr = F
  y : Direction D R
  lc : LC₁ N y.ψ
  inert : ∀ a ∈ inertia, y.ψ a = 0
  unit : y.ψ fr = 1

attribute [instance] Source.grp

namespace Source
variable {I : Subgroup H} {F : H} (P : Source R H I F)

def joint : P.D →* H × Multiplicative R where
  toFun x := (P.π x, Multiplicative.ofAdd (P.y.ψ x))
  map_one' := by
    rw [map_one, P.inert _ P.inertia.one_mem]
    rfl
  map_mul' x y := by
    rw [map_mul, P.y.add]
    rfl

abbrev Q := P.joint.range

def q : P.D →* P.Q := P.joint.rangeRestrict

theorem surjective : Function.Surjective P.q := P.joint.rangeRestrict_surjective

def forget : P.Q →* H := (MonoidHom.fst H (Multiplicative R)).comp P.joint.range.subtype

def read (s : P.Q) : R := s.val.2.toAdd

theorem joint_inj (s t : P.Q) (hp : P.forget s = P.forget t) (hy : P.read s = P.read t) :
    s = t :=
  Subtype.ext (Prod.ext hp (Multiplicative.toAdd.injective hy))

@[simp] theorem forget_q (g : P.D) : P.forget (P.q g) = P.π g := rfl
@[simp] theorem read_q (g : P.D) : P.read (P.q g) = P.y.ψ g := rfl
@[simp] theorem read_mul (g h : P.Q) : P.read (g*h) = P.read g + P.read h := rfl
@[simp] theorem read_one : P.read 1 = 0 := rfl

theorem onto_forget : Function.Surjective P.forget := by
  intro h
  obtain ⟨g, rfl⟩ := P.onto h
  exact ⟨P.q g, rfl⟩

theorem lc_q : LC₁ P.N P.q := by
  intro g
  exact ((P.continuous g).and (P.lc g)).mono
    (fun h hh => P.joint_inj _ _ hh.1 hh.2)

def refined : Subgroup P.Q := P.inertia.map P.q

theorem generate (g : P.Q) :
    ∃ (n : ℕ) (a : P.Q), a ∈ P.refined ∧ g = (P.q P.fr)^n * a := by
  obtain ⟨s,rfl⟩ := P.surjective g
  obtain ⟨n,a,ha,h⟩ := P.dense s {x | P.q x = P.q s} (P.lc_q s)
  change P.q (P.fr ^ n * a) = P.q s at h
  rw [map_mul, map_pow] at h
  exact ⟨n,P.q a,Subgroup.mem_map.mpr ⟨a,ha,rfl⟩,h.symm⟩

theorem read_inert (a : P.Q) (ha : a ∈ P.refined) : P.read a = 0 := by
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp ha
  exact P.inert x hx

theorem read_fr : P.read (P.q P.fr) = 1 := P.unit

theorem forget_fr : P.forget (P.q P.fr) = F := P.frob

theorem inert_surj (a : H) (ha : a ∈ I) :
    ∃ x : P.Q, x ∈ P.refined ∧ P.forget x = a := by
  rw [← P.image] at ha
  obtain ⟨s,hs,rfl⟩ := Subgroup.mem_map.mp ha
  exact ⟨P.q s,Subgroup.mem_map.mpr ⟨s,hs,rfl⟩,rfl⟩

theorem forget_inert {a : P.Q} (ha : a ∈ P.refined) : P.forget a ∈ I := by
  obtain ⟨s,hs,rfl⟩ := Subgroup.mem_map.mp ha
  have h : P.π s ∈ P.inertia.map P.π := Subgroup.mem_map.mpr ⟨s,hs,rfl⟩
  rw [P.image] at h
  exact h

theorem inert_inj {a b : P.Q} (ha : a ∈ P.refined) (hb : b ∈ P.refined)
    (h : P.forget a = P.forget b) : a = b :=
  P.joint_inj _ _ h ((P.read_inert a ha).trans (P.read_inert b hb).symm)



theorem finite [Finite R] [Finite H] : Finite P.Q :=
  Finite.of_injective (fun g : P.Q => (P.forget g, P.read g))
    (fun s t h => P.joint_inj s t (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem add_pow (z : P.Q → R) (hz : ∀ g h, z (g*h) = z g + z h)
    (s : P.Q) (n : ℕ) : z (s^n) = (n : R) * z s := by
  have h1 : z 1 = 0 := by simpa only [one_mul, left_eq_add] using hz 1 1
  induction n with
  | zero => rw [pow_zero, h1, Nat.cast_zero, zero_mul]
  | succ n ih => rw [pow_succ, hz, ih, Nat.cast_succ, add_mul, one_mul]

theorem read_cast (s : P.Q) : ∃ n : ℕ, P.read s = n := by
  obtain ⟨n,a,ha,rfl⟩ := P.generate s
  exact ⟨n, by rw [P.read_mul, P.read_inert a ha, add_zero,
    P.add_pow P.read P.read_mul, P.read_fr, mul_one]⟩

/-- A finite-dimensional algebra over a prime field satisfies this
without being reduced or even local. -/
theorem cast_unit_of_field {k : Type*} [Field k] (φ : k →+* R) (n : ℕ) :
    (n : R) = 0 ∨ IsUnit (n : R) := by
  rw [← map_natCast φ]
  by_cases h : (n : k) = 0
  · exact Or.inl (by rw [h,map_zero])
  · exact Or.inr (IsUnit.map φ (isUnit_iff_ne_zero.mpr h))

/-- On the kernel of the forgetting map, every additive character is
a multiple of the normalized unramified reading. -/
theorem kernel_multiple (units : ∀ n : ℕ, (n : R) = 0 ∨ IsUnit (n : R))
    (z : P.Q → R) (hz : ∀ g h, z (g*h) = z g + z h) :
    ∃ r : R, ∀ s, P.forget s = 1 → z s = P.read s * r := by
  by_cases ht : ∃ t, P.forget t = 1 ∧ P.read t ≠ 0
  · obtain ⟨t,ht,hn⟩ := ht
    obtain ⟨n,en⟩ := P.read_cast t
    have unit : IsUnit (P.read t) := by
      rw [en]
      exact (units n).resolve_left (by simpa only [en] using hn)
    obtain ⟨u,hu⟩ := unit
    refine ⟨↑u⁻¹ * z t, ?_⟩
    intro s hs
    obtain ⟨m,em⟩ := P.read_cast s
    have he : s^n = t^m := by
      apply P.joint_inj
      · rw [map_pow, map_pow, hs, ht, one_pow, one_pow]
      · rw [P.add_pow P.read P.read_mul, P.add_pow P.read P.read_mul, en, em, mul_comm]
    have h := congrArg z he
    rw [P.add_pow z hz, P.add_pow z hz, ← en, ← em] at h
    apply (show IsUnit (P.read t) from ⟨u,hu⟩).mul_left_cancel
    rw [h, mul_left_comm (P.read t), ← hu, ← mul_assoc (u : R), Units.mul_inv, one_mul]
  · refine ⟨0, fun s hs => ?_⟩
    have hy : P.read s = 0 := by
      by_contra hn
      exact ht ⟨s,hs,hn⟩
    have es : s = 1 := P.joint_inj _ _ (hs.trans (map_one _).symm) hy
    rw [es,mul_zero]
    exact by simpa only [one_mul,left_eq_add] using hz 1 1


theorem descend (units : ∀ n : ℕ, (n : R) = 0 ∨ IsUnit (n : R))
    (z : P.Q → R) (hz : ∀ g h, z (g*h) = z g + z h) :
    ∃ (r : R) (w : H → R), (∀ g h, w (g*h) = w g + w h) ∧
      ∀ s, z s = w (P.forget s) + P.read s * r := by
  obtain ⟨r,h⟩ := P.kernel_multiple units z hz
  let f : P.Q →* Multiplicative R := {
    toFun := fun s => Multiplicative.ofAdd (z s - P.read s * r)
    map_one' := by rw [h 1 (map_one _), sub_self]; rfl
    map_mul' := by
      intro s t
      rw [hz, P.read_mul, add_mul, add_sub_add_comm]
      rfl
  }
  have hker : P.forget.ker ≤ f.ker := by
    intro s hs
    apply MonoidHom.mem_ker.mpr
    change Multiplicative.ofAdd (z s - P.read s * r) = 1
    rw [h s (MonoidHom.mem_ker.mp hs), sub_self]
    rfl
  let φ := (⟨f,hker⟩ : {f : P.Q →* Multiplicative R // P.forget.ker ≤ f.ker})
  let w := P.forget.liftOfSurjective P.onto_forget φ
  refine ⟨r, fun g => (w g).toAdd, fun g t => ?_, fun s => ?_⟩
  · dsimp only; rw [map_mul]; rfl
  · have hw : w (P.forget s) = f s :=
      P.forget.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv P.onto_forget) φ s
    dsimp only; rw [hw]
    exact (sub_add_cancel _ _).symm

theorem detects (units : ∀ n : ℕ, (n : R) = 0 ∨ IsUnit (n : R))
    {t : P.Q} (hi : t ∈ P.refined) (det : Detects R I (P.forget t)) :
    Detects R P.refined t := by
  intro z hz ht a ha
  obtain ⟨r,w,hw,h⟩ := P.descend units z hz
  rw [h t, P.read_inert t hi, zero_mul, add_zero] at ht
  rw [h a, P.read_inert a ha, zero_mul, add_zero]
  exact det w hw ht _ (P.forget_inert ha)

end Source

variable (A : Sites Γ S) (P : ∀ v, Source R (A.D v) (A.inertia v) (A.fr v))

/-- The global group, the number of places, and both marks are unchanged. -/
def sites : Sites Γ S where
  D v := (P v).Q
  grp v := inferInstanceAs (Group (P v).Q)
  loc v := (A.loc v).comp (P v).forget
  fr v := (P v).q (P v).fr
  inertia v := (P v).refined
  q₀ := A.q₀
  q₁ := A.q₁
  distinct := A.distinct

def generator (v : S) : Generator (sites A P) R v where
  generate := (P v).generate
  y := (P v).read
  add := (P v).read_mul
  inert := (P v).read_inert
  fr := (P v).read_fr

theorem finite_sites [Finite R] [∀ v, Finite (A.D v)] (v : S) :
    Finite ((sites A P).D v) := (P v).finite

@[simp] theorem σ (v : S) : (sites A P).σ v = A.σ v := by
  change A.loc v ((P v).forget ((P v).q (P v).fr)) = A.loc v (A.fr v)
  rw [(P v).forget_fr]


theorem loc_q (v : S) (g : (P v).D) :
    (sites A P).loc v ((P v).q g) = A.loc v ((P v).π g) := rfl

theorem loc_unram (d : Direction Γ R) (v : S)
    (unram : ∀ g ∈ A.inertia v, d.ψ (A.loc v g) = 0) :
    ∀ g ∈ (sites A P).inertia v, d.ψ ((sites A P).loc v g) = 0 :=
  fun _ hg => unram _ ((P v).forget_inert hg)

theorem loc_fixed (d : Direction Γ R) (v : S)
    (fix : ∀ g, d.ψ (A.loc v g) = 0) :
    ∀ g, d.ψ ((sites A P).loc v g) = 0 :=
  fun g => fix ((P v).forget g)

variable [StarRing R] {χ : Γ →* R} {old : Finset S} (K : Kummer A χ old)
  (units : ∀ n : ℕ, (n : R) = 0 ∨ IsUnit (n : R))

def tame (v : old) : (P v).Q := ((P v).inert_surj _ (K.inertia v)).choose

theorem tame_mem (v : old) : tame A P K v ∈ (P v).refined :=
  ((P v).inert_surj _ (K.inertia v)).choose_spec.1

theorem tame_forget (v : old) : (P v).forget (tame A P K v) = K.τ v :=
  ((P v).inert_surj _ (K.inertia v)).choose_spec.2

theorem tame_loc (v : old) : (sites A P).loc v (tame A P K v) = A.loc v (K.τ v) :=
  congrArg (A.loc v) (tame_forget A P K v)

/-- Old-prime Kummer data use the same global cocycles and tame tests. -/
def kummer : Kummer (sites A P) χ old where
  apart := K.apart
  τ := tame A P K
  inertia := tame_mem A P K
  detects v := (P v).detects units (tame_mem A P K v)
    (by rw [tame_forget]; exact K.detects v)
  κ := K.κ
  cocycle := K.cocycle
  fixed := K.fixed
  diagonal v := by rw [tame_loc]; exact K.diagonal v
  off v w h := by rw [tame_loc]; exact K.off v w h

variable {W ι : Type*} [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  (c : Frobenius.Cochain f Γ ι) (u : S → ι → W)

theorem old_data (ho : OldData A old c u) :
    OldData (sites A P) old c u :=
  fun v => ⟨fun g => (ho v).1 ((P v).forget g), fun g => (ho v).2 ((P v).forget g)⟩

variable (Kc : Kummer A c.χ old)

theorem unramified (v : S) (hr : Kc.unramified c v) :
    (kummer A P Kc units).unramified c v :=
  fun _ hg => hr _ ((P v).forget_inert hg)

theorem coefficient (v : old) :
    (kummer A P Kc units).coeff c u v = Kc.coeff c u v := by
  change c.Z ((sites A P).loc v (tame A P Kc v)) (u v) = c.Z (A.loc v (Kc.τ v)) (u v)
  rw [tame_loc]


theorem prepare {t : R} (half : t + t = 1) :
    (kummer A P Kc units).prepare c u half = Kc.prepare c u half := by
  have e : (kummer A P Kc units).coeff (c.symmetrize half) u =
      Kc.coeff (c.symmetrize half) u := by
    funext v
    change (c.symmetrize half).Z ((sites A P).loc v (tame A P Kc v)) (u v) =
      (c.symmetrize half).Z (A.loc v (Kc.τ v)) (u v)
    rw [tame_loc]
  unfold Kummer.prepare
  rw [e]
  rfl

/-- The local enlargement has no effect on the globally computed
normalized Frobenius matrix at any place. -/
theorem value {t : R} (half : t + t = 1) (v : S) :
    ((kummer A P Kc units).prepare c u half).value ((sites A P).σ v) =
      (Kc.prepare c u half).value (A.σ v) := by
  rw [prepare, σ]


omit [StarRing R]

/-- The normalized character in the enlarged group pulls back to exactly
the auxiliary unramified character on the absolute local group. -/
theorem edge_pullback (d : Direction Γ R) (v : S) (g h : (P v).D) :
    edge ((sites A P).atLocal d v) (χ.comp ((sites A P).loc v))
      (generator A P v).y ((P v).q g) ((P v).q h) =
      d.ψ (A.loc v ((P v).π g)) * (χ (A.loc v ((P v).π g)) * (P v).y.ψ h) := rfl

include P in
theorem old_generate (v : S) (g : A.D v) :
    ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a := by
  obtain ⟨s,rfl⟩ := (P v).onto_forget g
  obtain ⟨n,a,ha,rfl⟩ := (P v).generate s
  exact ⟨n,(P v).forget a,(P v).forget_inert ha, by rw [map_mul,map_pow,(P v).forget_fr]⟩

/-- Refinement is strict exactly at places where a normalized additive
unramified character cannot already be read off the old record. -/
theorem bijective_iff (v : S) :
    Function.Bijective (P v).forget ↔ Nonempty (Generator A R v) := by
  constructor
  · intro h
    let e := MulEquiv.ofBijective (P v).forget h
    have back (s : A.D v) : (P v).forget (e.symm s) = s := e.apply_symm_apply _
    refine ⟨⟨old_generate A P v, fun s => (P v).read (e.symm s), ?_, ?_, ?_⟩⟩
    · intro s t
      dsimp only
      rw [map_mul,(P v).read_mul]
    · intro s hs
      obtain ⟨a,ha,ha'⟩ := (P v).inert_surj s hs
      have hx : e.symm s = a := h.1 ((back s).trans ha'.symm)
      exact (congrArg (P v).read hx).trans ((P v).read_inert _ ha)
    · have hx : e.symm (A.fr v) = (P v).q (P v).fr :=
        h.1 ((back _).trans (P v).forget_fr.symm)
      exact (congrArg (P v).read hx).trans (P v).read_fr
  · rintro ⟨Y⟩
    have e : (P v).read = fun s => Y.y ((P v).forget s) := by
      exact Sites.determined _ _ (P v).generate _ _ (P v).read_mul
        (fun s t => by simp only [map_mul, Y.add]) (P v).read_inert
        (fun _ ha => Y.inert _ ((P v).forget_inert ha))
        (by rw [(P v).read_fr, (P v).forget_fr, Y.fr])
    refine ⟨?_, (P v).onto_forget⟩
    intro x y h
    apply (P v).joint_inj _ _ h
    rw [e]
    exact congrArg Y.y h

theorem strict_of_inert_frobenius [Nontrivial R] (v : S) (h : A.fr v ∈ A.inertia v) :
    ¬ Function.Injective (P v).forget := by
  intro inj
  obtain ⟨Y⟩ := (bijective_iff A P v).mp ⟨inj,(P v).onto_forget⟩
  exact zero_ne_one ((Y.inert _ h).symm.trans Y.fr)

end Selmer.LocalQuotient

#print axioms Selmer.LocalQuotient.Source.lc_q
#print axioms Selmer.LocalQuotient.Source.generate
#print axioms Selmer.LocalQuotient.Source.descend
#print axioms Selmer.LocalQuotient.Source.detects
#print axioms Selmer.LocalQuotient.generator
#print axioms Selmer.LocalQuotient.finite_sites
#print axioms Selmer.LocalQuotient.kummer
#print axioms Selmer.LocalQuotient.value
#print axioms Selmer.LocalQuotient.edge_pullback
#print axioms Selmer.LocalQuotient.bijective_iff
#print axioms Selmer.LocalQuotient.strict_of_inert_frobenius

