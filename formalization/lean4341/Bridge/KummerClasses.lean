import Bridge.TwistedScalars

/-!
# Unit classes and additive characters on an open subgroup

For N fixing the p-th roots of unity, the Kummer cocycle of a local
unit in the field fixed by N is an additive character. The map onto
characters has kernel exactly the p-th powers. Conjugation on the
source corresponds to the twisted action on the target.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace ECPoints.Local.Classes
open OAI.NumberTheory.Transcendence Arith LocalCoh Arith.Local
open Function IntermediateField Representation Module

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "G" => GQp p
local notation "L" => Qpbar p

def whole (p : ℕ) [Fact p.Prime] : Base p (GQp p) := ⟨MonoidHom.id _,.id⟩
def tate (p : ℕ) [Fact p.Prime] := (whole p).T

variable (N : Subgroup (GQp p)) (op : IsOpen (N : Set (GQp p)))
  (tr : N ≤ (tate p).ker)

local notation "A" => Additive (fixedField N)ˣ
local notation "X" => Z (trivR k N)

def small : Base p N := ⟨N.subtype,op.isOpenEmbedding_subtypeVal⟩

def inc : (fixedField N)ˣ →* Lˣ := Units.map (fixedField N).val.toMonoidHom

theorem inc_inj : Injective (inc N) :=
  fun _ _ h => Units.ext (Subtype.ext (congrArg Units.val h))

theorem inc_range (u : Lˣ) :
    u ∈ (inc N).range ↔ ∀ n : N, (whole p).act n.val u = u := by
  constructor
  · rintro ⟨v,rfl⟩ n
    exact Units.ext ((mem_fixedField_iff N _).mp v.val.property _ n.property)
  · intro h
    let x : fixedField N := ⟨u.val,(mem_fixedField_iff N _).mpr
      (fun g hg => congrArg Units.val (h ⟨g,hg⟩))⟩
    exact ⟨Units.mk0 x (fun hx => u.ne_zero (congrArg Subtype.val hx)),Units.ext rfl⟩

theorem same_range : (small N op).inc.range = (inc N).range := by
  ext u
  rw [(small N op).range_inc,inc_range]
  rfl

include tr in
theorem roots (u : Lˣ) (h : u^p = 1) : u ∈ (inc N).range := by
  obtain ⟨x,rfl⟩ := Base.exists_root p p h
  refine (inc_range N _).mpr fun n => ?_
  rw [(whole p).act_root]
  change Base.root p p (tate p n.val x) = Base.root p p x
  rw [MonoidHom.mem_ker.mp (tr n.property)]
  rfl

include tr in
theorem trivial : (small N op).T = trivR k N := by
  apply MonoidHom.ext
  intro n
  exact MonoidHom.mem_ker.mp (tr n.property)

def Wit (z : X) (u : Lˣ) :=
  ∀ n : N, Base.root p p (z.val n) = (whole p).act n.val u / u

variable {N} in
theorem unique {z y : X} {u : Lˣ} (h : Wit N z u) (h' : Wit N y u) : z = y :=
  Subtype.ext <| funext fun n => Base.inj_root p p ((h n).trans (h' n).symm)

include tr op in
theorem exists_witness (x : A) : ∃ z : X, ∃ u : Lˣ, u^p = inc N x.toMul ∧ Wit N z u := by
  obtain ⟨u,hu⟩ := Base.surj_pow (p := p) (inc N x.toMul)
  have hr : u ∈ (small N op).R := by
    change powMonoidHom p u ∈ (small N op).inc.range
    rw [hu,same_range]
    exact ⟨x.toMul,rfl⟩
  obtain ⟨z,hz⟩ := (small N op).exists_wit hr
  refine ⟨⟨z.val,by rw [← trivial N op tr]; exact z.property⟩,u,hu,?_⟩
  exact fun n => hz n

include tr in
theorem unique_power {u v : Lˣ} (e : u^p = v^p)
    {z y : X} (h : Wit N z u) (h' : Wit N y v) : z = y := by
  have t : u / v ∈ (inc N).range := roots N tr _ (by rw [div_pow,e,div_self'])
  refine unique h (fun n => ?_)
  have eq := (inc_range N _).mp t n
  rw [map_div] at eq
  rw [h',eq_comm,← div_eq_one,div_div_div_comm,eq,div_self']

def select (x : A) : X := (exists_witness N op tr x).choose

theorem select_spec (x : A) : ∃ u : Lˣ, u^p = inc N x.toMul ∧ Wit N (select N op tr x) u :=
  (exists_witness N op tr x).choose_spec

def mapTo : A →+ X := AddMonoidHom.mk' (select N op tr) (by
  intro x y
  obtain ⟨u,hu,h⟩ := select_spec N op tr x
  obtain ⟨v,hv,h'⟩ := select_spec N op tr y
  obtain ⟨w,hw,hw'⟩ := select_spec N op tr (x+y)
  refine unique_power N tr (u := w) (v := u*v) ?_ hw' (fun n => ?_)
  · rw [hw,mul_pow,hu,hv]
    exact map_mul (inc N) x.toMul y.toMul
  · change Base.root p p (_+_) = _
    rw [AddChar.map_add_eq_mul,h n,h' n,map_mul,div_mul_div_comm])

theorem onto : Surjective (mapTo N op tr) := by
  intro z
  let y : Z (small N op).T := ⟨z.val,by rw [trivial N op tr]; exact z.property⟩
  obtain ⟨u,h⟩ := (small N op).witness y
  have ht : u^p ∈ (inc N).range := by rw [← same_range N op]; exact h.mem
  obtain ⟨x,hx⟩ := ht
  obtain ⟨v,hv,hv'⟩ := select_spec N op tr (Additive.ofMul x)
  exact ⟨Additive.ofMul x,unique_power N tr (hv.trans hx) hv' (fun n => h n)⟩

theorem kernel (x : A) : mapTo N op tr x = 0 ↔ ∃ y : A, p • y = x := by
  constructor
  · intro he
    obtain ⟨u,hu,h⟩ := select_spec N op tr x
    have mem : u ∈ (inc N).range := by
      refine (inc_range N u).mpr fun n => div_eq_one.mp ?_
      change select N op tr x = 0 at he
      rw [he] at h
      rw [← h n]
      exact AddChar.map_zero_eq_one _
    obtain ⟨v,rfl⟩ := mem
    refine ⟨Additive.ofMul v,Additive.toMul.injective (inc_inj N ?_)⟩
    change inc N (v^p) = inc N x.toMul
    rw [map_pow,hu]
  · rintro ⟨y,rfl⟩
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul k,ZMod.natCast_self,zero_smul]

variable [N.Normal]

theorem equivariant (g : G) (x y : A)
    (e : inc N y.toMul = (whole p).act g (inc N x.toMul)) :
    mapTo N op tr y = Euler.twisted N (tate p) g (mapTo N op tr x) := by
  obtain ⟨u,hu,h⟩ := select_spec N op tr x
  obtain ⟨v,hv,h'⟩ := select_spec N op tr y
  refine unique_power N tr (u := v) (v := (whole p).act g u) ?_ h' ?_
  · rw [hv,e,← map_pow,hu]
  · intro n
    have he : n = Euler.conjugate g (Euler.conjugate g⁻¹ n) := by
      apply Subtype.ext
      simp [Euler.conjugate,mul_assoc]
    let m := Euler.conjugate g⁻¹ n
    rw [he,Euler.twisted_act]
    change Base.root p p ((whole p).T g ((select N op tr x).val m)) =
      (whole p).act (Euler.conjugate g m).val ((whole p).act g u) / _
    rw [← (whole p).act_root,h m,map_div,← MulAut.mul_apply,← MulAut.mul_apply,
      ← map_mul,← map_mul]
    simp [Euler.conjugate,mul_assoc]

omit [N.Normal] in
include op tr in
theorem finite_X : Finite X := by
  have h := (small N op).card_Z
  rw [trivial N op tr] at h
  exact Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end ECPoints.Local.Classes

#print axioms ECPoints.Local.Classes.onto
#print axioms ECPoints.Local.Classes.kernel
#print axioms ECPoints.Local.Classes.equivariant
