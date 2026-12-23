import MRField.RankGrid
import MRChecks.Integrality

/-! Cyclotomic factors for the actual lower-layer rotations of a character grid. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling SAV Finset
open OAI.NumberTheory.Transcendence.Arith.CFT
open MRChecks.Action MRChecks.Power
open scoped Classical
variable {p t : ℕ} [hp : Fact p.Prime]

theorem pi_ne_zero (p t : ℕ) [hp : Fact p.Prime] : Coeff.pi p t ≠ 0 :=
  sub_ne_zero.mpr ((Coeff.primitive p t).toInteger_isPrimitiveRoot.ne_one
    (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)))

def exponent (x : Indices p t) := (coordinates _ x).choose

theorem exponent_eq (x : Indices p t) : generator _ ^ exponent x = x :=
  (coordinates _ x).choose_spec

theorem exp_unique (x : Indices p t) (n : ℕ) (h : generator _ ^ n = x) :
    Coeff.z p t ^ exponent x = Coeff.z p t ^ n := by
  have hz : orderOf (Coeff.z p t) = p^(t+1) :=
    (Coeff.primitive p t).toInteger_isPrimitiveRoot.eq_orderOf.symm
  have hf := orderOf_pos_iff.mp (hz.symm ▸ (pow_pos hp.out.pos _ : 0 < p^(t+1)) :
    0 < orderOf (Coeff.z p t))
  rw [hf.pow_eq_pow_iff_modEq,hz,← generator_order (p^(t+1)),
    ← (isOfFinOrder_of_finite _).pow_eq_pow_iff_modEq,exponent_eq,h]

def scalar (p t : ℕ) [Fact p.Prime] : Indices p t →* Coeff.O p t where
  toFun x := Coeff.z p t ^ exponent x
  map_one' := (exp_unique 1 0 (pow_zero _)).trans (pow_zero _)
  map_mul' x y := (exp_unique (x*y) (exponent x + exponent y)
    (by rw [pow_add (generator _),exponent_eq,exponent_eq])).trans (pow_add _ _ _)

/-- The scalar agrees with the translation used in Orbit.twisted. -/
theorem scalar_shift (M : Type) [AddCommGroup M] (x : Indices p t) :
    Coeff.realizes (root p t M) (polynomial p t M) (scalar p t x) =
      shift (LastStep p t) M x := by
  change Coeff.realizes _ _ (Coeff.z p t ^ exponent x) = _
  rw [map_pow,Coeff.realizes_z,root,← map_pow,exponent_eq]

def digit (x : Indices p t) : Coeff.O p t :=
  ∑ i ∈ range (exponent x), Coeff.z p t ^ i

theorem digit_eq (x : Indices p t) :
    1 + Coeff.pi p t * digit x = scalar p t x := by
  unfold digit Coeff.pi
  rw [mul_geom_sum,add_sub_cancel]
  rfl

theorem digit_mul (x y : Indices p t) :
    digit (x*y) = digit x + digit y + Coeff.pi p t * digit x * digit y := by
  apply mul_left_cancel₀ (pi_ne_zero p t)
  apply add_left_cancel (a := (1 : Coeff.O p t))
  rw [digit_eq,map_mul,← digit_eq,← digit_eq]
  ring

variable {l M : ℕ}
def vertex (u v : Fin l → Fin M) (S : Finset (Fin l)) (i : Fin l) :=
  if i ∈ S then v i else u i

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

/-- No growth assumption at the puncture is needed for the action. -/
structure Grid (k : Type) [Field k] [NumberField k] (p m t l M : ℕ) where
  χ : (Fin l → Fin M) → Character k
  factors : Fin l → Fin M → Hecke (Arch.number k)
  change : ∀ w w', Arch.idele k (χ w / χ w') =
    ∏ j, factors j (w j) / factors j (w' j)
  order : ∀ w, orderOf (submark p (m+1) t (χ w)) = p^(t+1)

def fromRank {Γ : Type} {V : AbVar k} {X : ℕ} {Z : ℝ} {paint : Character k → Γ}
    (R : RankGrid V p m t l M X Z paint) : Grid k p m t l M :=
  ⟨R.χ,R.factors,R.change,fun w => (R.layer w).choose⟩

variable (F : Grid k p m t l M) (u v : Fin l → Fin M)
    (sign : Indices p t →* Indices p t)

def rot (S : Finset (Fin l)) : GK k →* Indices p t :=
  sign.comp (Character.rotation (F.order (vertex u v S)))

def switch (i : Fin l) : GK k →* Indices p t :=
  rot F u v sign {i} / rot F u v sign ∅

omit hp in
theorem edge (B : Finset (Fin l)) (i : Fin l) (hi : i ∉ B) (g : GK k) :
    rot F u v sign (insert i B) g = switch F u v sign i g * rot F u v sign B g := by
  have h : F.χ (vertex u v (insert i B)) / F.χ (vertex u v B) =
      F.χ (vertex u v {i}) / F.χ (vertex u v ∅) := by
    apply (Arch.idele k).injective
    rw [F.change,F.change]
    apply prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simp [vertex,hi]
    simp [vertex,hj]
  have e := congrArg (fun χ : Character k => χ g) h
  simp only [Char.div_apply] at e
  apply (div_eq_iff_eq_mul).mp
  change sign _ / sign _ = sign _ / sign _
  rw [← map_div,← map_div]
  apply congrArg sign
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_div,Units.val_div_eq_div_val,Character.rotation_val,
    submark,Char.pow_apply,← div_pow,e]

def slope (g : GK k) (i : Fin l) := digit (switch F u v sign i g)
def weight (S : Finset (Fin l)) (g : GK k) := scalar p t (rot F u v sign S g)

theorem law (g h : GK k) (i : Fin l) :
    slope F u v sign (g*h) i = slope F u v sign g i + slope F u v sign h i +
      Coeff.pi p t * slope F u v sign g i * slope F u v sign h i := by
  unfold slope
  rw [map_mul,digit_mul]

theorem factor_prod {ι R : Type} [DecidableEq ι] [CommRing R] (π : R) (a : ι → R)
    (T : Finset ι) (d : List ι) (nd : d.Nodup) (sub : T ⊆ d.toFinset) :
    factor π a T d = ∏ i ∈ T, (1 + π * a i) := by
  have e : factor π a T d = (d.map fun i => if i ∈ T then 1+π*a i else 1).prod := by
    clear nd sub
    induction d with
    | nil => rfl
    | cons i d ih => simp only [MRChecks.Action.factor,List.map_cons,List.prod_cons,ih]
  rw [e,← List.prod_toFinset _ nd,prod_ite_mem,inter_eq_right.mpr sub]

theorem action (B T : Finset (Fin l)) (dis : Disjoint B T)
    (d : List (Fin l)) (nd : d.Nodup) (sub : T ⊆ d.toFinset) (g : GK k) :
    factor (Coeff.pi p t) (slope F u v sign g) T d * weight F u v sign B g =
      weight F u v sign (B ∪ T) g := by
  rw [factor_prod _ _ _ _ nd sub]
  clear sub
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨hb,hd⟩ := Finset.disjoint_insert_right.mp dis
    rw [prod_insert hi,mul_assoc,ih hd,union_insert]
    unfold weight slope
    rw [digit_eq,edge F u v sign _ i (by simp [hi,hb]),map_mul]

end QAInterp
#print axioms QAInterp.fromRank
#print axioms QAInterp.scalar_shift
#print axioms QAInterp.law
#print axioms QAInterp.action

namespace QAInterp
open MRField MRField.Orbit SAV Finset MRChecks.Power
variable {k : Type} [Field k] [NumberField k] {m p t l M : ℕ} [hp : Fact p.Prime]
    (F : Grid k p m t l M) (u v : Fin l → Fin M) (sign : Indices p t →* Indices p t)
    {T : Type} [AddCommGroup T] [Module (Coeff.O p t) T]
    (ρ : GK k →* Module.End (Coeff.O p t) T)

def base (B : Finset (Fin l)) (g : GK k) : Module.End (Coeff.O p t) T :=
  weight F u v sign B g • ρ g

def left (B : Finset (Fin l)) (e : GK k × GK k) :
    (GK k → T) →ₗ[Coeff.O p t] T :=
  (base F u v sign ρ B e.1).comp (LinearMap.proj e.2)

def right (e : GK k × GK k) : (GK k → T) →ₗ[Coeff.O p t] T :=
  (LinearMap.proj e.1 : (GK k → T) →ₗ[Coeff.O p t] T) - LinearMap.proj (e.1 * e.2)

def Cross (S : Finset (Fin l)) (x : GK k → T) : Prop :=
  ∀ g h, x (g*h) = x g + base F u v sign ρ S g (x h)

theorem identity (B U : Finset (Fin l)) (dis : Disjoint B U)
    (d : List (Fin l)) (nd : d.Nodup) (sub : U ⊆ d.toFinset)
    (x : GK k → T) (g h : GK k) :
    MRChecks.Action.factor (Coeff.pi p t) (slope F u v sign g) U d •
      left F u v sign ρ B (g,h) x = base F u v sign ρ (B ∪ U) g (x h) := by
  change _ • (weight F u v sign B g • ρ g (x h)) = _
  rw [← mul_smul,action F u v sign B U dis d nd sub g]
  rfl

theorem equation (D : Finset (Fin l)) (x : Finset (Fin l) → GK k → T)
    (hx : ∀ S ⊆ D, Cross F u v sign ρ S (x S))
    (B U : Finset (Fin l)) (sub : B ∪ U ⊆ D) (dis : Disjoint B U)
    (e : GK k × GK k) :
    MRChecks.Action.factor (Coeff.pi p t) (slope F u v sign e.1) U D.toList •
      left F u v sign ρ B e (Coeff.pi p t • x (B ∪ U)) +
        right (p := p) (t := t) e (Coeff.pi p t • x (B ∪ U)) ∈
          multiples (Coeff.pi p t) (#D) T := by
  obtain ⟨g,h⟩ := e
  have hu : U ⊆ D.toList.toFinset := by
    rw [toList_toFinset]
    exact subset_union_right.trans sub
  rw [identity F u v sign ρ B U dis _ D.nodup_toList hu]
  simp only [right,LinearMap.sub_apply,LinearMap.proj_apply]
  simp only [Pi.smul_apply,hx _ sub g h,map_smul,smul_add]
  convert Submodule.zero_mem (multiples (Coeff.pi p t) (#D) T) using 1
  abel

end QAInterp
#print axioms QAInterp.equation
