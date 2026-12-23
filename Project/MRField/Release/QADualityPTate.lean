import MRField.Release.QADualityPadic

/-!
# The ordinary p-power Tate module of an additive group

Use its compatible sequences as actual functions. Scalar multiplication
by a p-adic integer at level n is its ordinary residue modulo p^n.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace QADuality
open scoped Classical
variable {M N U : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U]
    {p : ℕ}

def PTate (p : ℕ) (M : Type) [AddCommGroup M] : AddSubgroup (ℕ → M) where
  carrier := {x | x 0 = 0 ∧ ∀ n, p • x (n+1) = x n}
  zero_mem' := ⟨rfl,fun _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨by simp [hx,hy],fun n => by simp [smul_add,sx,sy]⟩
  neg_mem' := by
    rintro x ⟨hx,sx⟩
    exact ⟨by simp [hx],fun n => by simp [sx]⟩

namespace PTate
def eval (n : ℕ) : PTate p M →+ M := AddMonoidHom.mk' (fun x => x.val n) (fun _ _ => rfl)

theorem lower (x : PTate p M) (n b : ℕ) :
    p^b • x.val (b+n) = x.val n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,mul_smul,show b+1+n = b+n+1 by omega,x.prop.2,ih]

theorem killed (x : PTate p M) (n : ℕ) : p^n • x.val n = 0 :=
  (lower x 0 n).trans x.prop.1

@[ext] theorem ext {x y : PTate p M} (e : ∀ i, x.val i = y.val i) : x = y :=
  Subtype.ext (funext e)

def map (f : M →+ N) : PTate p M →+ PTate p N where
  toFun x := ⟨fun n => f (x.val n),by
    exact ⟨(congrArg f x.prop.1).trans (map_zero f),fun n =>
      (map_nsmul f p _).symm.trans (congrArg f (x.prop.2 n))⟩⟩
  map_zero' := ext fun _ => map_zero f
  map_add' _ _ := ext fun _ => map_add f _ _

theorem map_apply (f : M →+ N) (x : PTate p M) (n : ℕ) :
    (map f x).val n = f (x.val n) := rfl

variable [hp : Fact p.Prime]

def scale (z : ℤ_[p]) : AddMonoid.End (PTate p M) where
  toFun x := ⟨fun n => Scalars.repr z n • x.val n,by
    refine ⟨by simp [x.prop.1],fun n => ?_⟩
    dsimp only
    rw [smul_comm p,x.prop.2]
    exact Scalars.agree z (Nat.le_succ n) (killed x n)⟩
  map_zero' := ext fun _ => smul_zero _
  map_add' _ _ := ext fun _ => smul_add _ _ _

theorem scale_apply (z : ℤ_[p]) (x : PTate p M) (n : ℕ) :
    (scale z x).val n = Scalars.repr z n • x.val n := rfl

def primary (x : PTate p M) (n : ℕ) : AddCommGroup.primaryComponent M p :=
  ⟨_,AddCommGroup.mem_primaryComponent.mpr ⟨n,killed x n⟩⟩

theorem scale_primary (z : ℤ_[p]) (x : PTate p M) (n : ℕ) :
    primary (scale z x) n = Scalars.action p M z (primary x n) :=
  (Scalars.on_level z (primary x n) (n := n) (Subtype.ext (killed x n))).symm

def scalars (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :
    ℤ_[p] →+* AddMonoid.End (PTate p M) where
  toFun := scale
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    refine ext fun n => congrArg Subtype.val (show primary (scale (0 : ℤ_[p]) x) n = 0 from ?_)
    rw [scale_primary,map_zero];rfl
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    refine ext fun n => congrArg Subtype.val (show primary (scale (1 : ℤ_[p]) x) n = primary x n from ?_)
    rw [scale_primary,map_one];rfl
  map_add' u v := by
    apply AddMonoidHom.ext
    intro x
    refine ext fun n => congrArg Subtype.val (show primary (scale (u+v) x) n =
      primary (scale u x) n + primary (scale v x) n from ?_)
    rw [scale_primary,scale_primary,scale_primary,map_add];rfl
  map_mul' u v := by
    apply AddMonoidHom.ext
    intro x
    refine ext fun n => congrArg Subtype.val (show primary (scale (u*v) x) n =
      primary (scale u (scale v x)) n from ?_)
    rw [scale_primary,scale_primary,scale_primary,map_mul];rfl

end PTate
end QADuality
#print axioms QADuality.PTate.killed
#print axioms QADuality.PTate.map
#print axioms QADuality.PTate.scale_primary
#print axioms QADuality.PTate.scalars
