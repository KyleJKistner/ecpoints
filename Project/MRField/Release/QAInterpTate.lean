import MRField.Release.QAInterpFaces
import MRField.Residual
import MRField.LocalCondition

/-! The inverse limit for the host trace-zero point group, with its actual
cyclotomic scalar, integral Galois action and finite digit projections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Orbit SAV MRChecks.Power
open scoped Classical
variable {p t : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]

scoped instance pointModule (p t : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :
    Module (Coeff.O p t) (Points p t M) :=
  Module.compHom _ (Coeff.realizes (root p t M) (polynomial p t M)).toRingHom

theorem pi_smul (x : Points p t M) : Coeff.pi p t • x = delta p t M x :=
  DFunLike.congr_fun (Coeff.realizes_pi (root p t M) (polynomial p t M)) x

theorem scalar_smul (a : Indices p t) (x : Points p t M) :
    scalar p t a • x = shift (LastStep p t) M a x :=
  DFunLike.congr_fun (scalar_shift M a) x

def tower (p t : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :
    Submodule (Coeff.O p t) (ℕ → Points p t M) where
  carrier := {x | x 0 = 0 ∧ ∀ n, Coeff.pi p t • x (n+1) = x n}
  zero_mem' := ⟨rfl,fun _ => smul_zero _⟩
  add_mem' := fun {x y} hx hy =>
    ⟨by simp [hx.1,hy.1],fun n => by simp [smul_add,hx.2,hy.2]⟩
  smul_mem' := fun c x hx =>
    ⟨by simp [hx.1],fun n => (smul_comm _ c _).trans (congrArg (c • ·) (hx.2 n))⟩

abbrev Tate (p t : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] := ↥(tower p t M)

theorem regular_tate (p t : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :
    regular (Coeff.pi p t) (Tate p t M) := by
  have inj : Function.Injective fun x : Tate p t M => Coeff.pi p t • x := by
    intro x y h
    apply Subtype.ext
    funext n
    exact (x.prop.2 n).symm.trans ((congrFun (congrArg Subtype.val h) (n+1)).trans (y.prop.2 n))
  intro n
  induction n with
  | zero => simp [Function.Injective]
  | succ n ih =>
    intro x y h
    simp only [pow_succ' (Coeff.pi p t),mul_smul] at h
    exact ih (inj h)

theorem value_zero (x : Tate p t M) (n : ℕ) :
    x.val n = 0 ↔ x ∈ multiples (Coeff.pi p t) n (Tate p t M) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => ⟨x,by simp⟩,fun _ => x.prop.1⟩
  | succ n ih =>
    constructor
    · intro h
      let y : Tate p t M := ⟨fun i => x.val (i+1),by
        refine ⟨?_,fun i => x.prop.2 (i+1)⟩
        have hz (j : ℕ) (hj : j ≤ n+1) : x.val j = 0 := by
          induction hj using Nat.decreasingInduction with
          | self => exact h
          | of_succ j _ ih => rw [← x.prop.2 j,ih,smul_zero]
        exact hz 1 (by omega)⟩
      obtain ⟨z,hz⟩ := (ih y).mp h
      refine ⟨z,?_⟩
      rw [pow_succ' (Coeff.pi p t),mul_smul,← hz]
      exact Subtype.ext (funext fun i => (x.prop.2 i).symm)
    rintro ⟨z,rfl⟩
    rw [pow_succ' (Coeff.pi p t),mul_smul]
    exact ((Coeff.pi p t ^ n • z).prop.2 n).trans ((ih _).mpr ⟨z,rfl⟩)

theorem value_eq (x y : Tate p t M) (n : ℕ) :
    x.val n = y.val n ↔ (Submodule.Quotient.mk x : Dig (Coeff.pi p t) n (Tate p t M)) =
      Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq,← value_zero]
  exact sub_eq_zero.symm

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
abbrev Trace (A : AbVar k) (p t : ℕ) [Fact p.Prime] := Tate p t (Geom A)

theorem finite_one (p t : ℕ) [Fact p.Prime] :
    Finite (Dig (Coeff.pi p t) 1 (Trace A p t)) := by
  have hf := finite_level p t A 1
  rw [level.one] at hf
  let r := Function.surjInv (Submodule.Quotient.mk_surjective
    (multiples (Coeff.pi p t) 1 (Trace A p t)))
  let f : Dig (Coeff.pi p t) 1 (Trace A p t) → (delta p t (Geom A)).ker :=
    fun x => ⟨(r x).val 1,by
      exact (pi_smul ((r x).val 1)).symm.trans (((r x).prop.2 0).trans (r x).prop.1)⟩
  apply Finite.of_injective f
  intro x y h
  have e := (value_eq (r x) (r y) 1).mp (congrArg Subtype.val h)
  have hr (a) : Submodule.Quotient.mk (r a) = a :=
    Function.surjInv_eq (Submodule.Quotient.mk_surjective _) _
  exact (hr x).symm.trans (e.trans (hr y))

variable {G : Type} [Group G] [TopologicalSpace G] (σ : DiscreteAction G M)

def untwisted (p t : ℕ) [Fact p.Prime] (g : G) :
    Module.End (Coeff.O p t) (Points p t M) where
  toFun := Orbit.map (LastStep p t) (σ.act g)
  map_add' := map_add _
  map_smul' a x := by
    have hc : @Commute (AddMonoid.End (Points p t M)) _ (Orbit.map (LastStep p t) (σ.act g) : AddMonoid.End (Points p t M)) (root p t M) := by
      apply AddMonoidHom.ext
      intro y
      rfl
    exact DFunLike.congr_fun (Coeff.commutes _ (polynomial p t M) hc a).eq x

theorem tower_ext {x y : Tate p t M}
    (e : ∀ i j, (x.val i).val j = (y.val i).val j) : x = y :=
  Subtype.ext (funext fun i => Subtype.ext (funext (e i)))

def liftRep (p t : ℕ) [Fact p.Prime] (g : G) :
    Module.End (Coeff.O p t) (Tate p t M) :=
    { toFun x := ⟨fun i => untwisted σ p t g (x.val i),
        ⟨by dsimp only; rw [x.prop.1,map_zero],fun n => by
          rw [← map_smul,x.prop.2]⟩⟩
      map_add' x y := Subtype.ext (funext fun i => map_add (untwisted σ p t g) _ _)
      map_smul' a x := Subtype.ext (funext fun i => map_smul (untwisted σ p t g) _ _) }

theorem lift_val (g : G) (x : Tate p t M) (i : ℕ) (j : Indices p t) :
    ((liftRep σ p t g x).val i).val j = σ.act g ((x.val i).val j) := rfl

def rep (p t : ℕ) [Fact p.Prime] : G →* Module.End (Coeff.O p t) (Tate p t M) where
  toFun := liftRep σ p t
  map_one' := by
    apply LinearMap.ext
    intro x
    apply tower_ext
    intro i j
    rw [lift_val,map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply tower_ext
    intro i j
    rw [Module.End.mul_apply,lift_val,lift_val,lift_val,map_mul]
    rfl

end QAInterp
#print axioms QAInterp.regular_tate
#print axioms QAInterp.finite_one
#print axioms QAInterp.rep
