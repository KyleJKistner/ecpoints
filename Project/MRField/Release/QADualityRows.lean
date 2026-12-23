import MRField.Release.QADualityCofinal

/-!
# Moving the finite trace constraint through the inverse limit

Rows are ordinary Tate modules. Their sum on the last subgroup vanishes.
Every such array gives a compatible parameter tower, and the comparison
respects geometric maps, the positive generator and p-adic scalars.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace QADuality.Cofinal
open MRField Orbit QAInterp
open scoped Classical
variable {p a : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]
local notation "e" => Coeff.e p a
local notation "R" => Coeff.O p a
local notation "π" => Coeff.pi p a
local notation "V" => Points p a M
local notation "Y" => Tate p a M
local notation "u" => unit p a
local notation "H" => LastStep p a
local notation "C" => Indices p a
local notation "W" => Points p a (PTate p M)

def entry (i : C) : V →+ M :=
  AddMonoidHom.mk' (fun x => x.val i) (fun _ _ => rfl)

def transpose : PTate p V →+ W where
  toFun x := ⟨fun i => PTate.map (entry i) x,fun i => by
    apply PTate.ext
    intro b
    change PTate.eval (M := M) (p := p) b
      (Orbit.trace H (fun j => PTate.map (entry j) x) i) = 0
    unfold Orbit.trace
    rw [map_sum]
    exact (Orbit.mem.mp (x.val b).prop) i⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun i => map_add (PTate.map (entry i)) x y)

def collect (x : W) : PTate p V :=
  ⟨fun b => Orbit.map H (PTate.eval (M := M) (p := p) b) x,
    ⟨Subtype.ext (funext fun i => (x.val i).prop.1),
      fun b => Subtype.ext (funext fun i => (x.val i).prop.2 b)⟩⟩

theorem transpose_collect (x : W) : transpose (collect x) = x :=
  Subtype.ext (funext fun _ => PTate.ext fun _ => rfl)

theorem collect_transpose (x : PTate p V) : collect (transpose x) = x :=
  PTate.ext fun _ => Subtype.ext (funext fun _ => rfl)

def rows : Y ≃+ W :=
  equiv.trans (AddEquiv.ofBijective transpose
    ⟨Function.LeftInverse.injective (f := transpose) (g := collect) collect_transpose,
      fun x => ⟨collect x,transpose_collect x⟩⟩)

theorem rows_apply (x : Y) (i : C) (b : ℕ) :
    ((rows x).val i).val b = ((compress x).val b).val i := rfl

theorem linear (f : M →+ M) (c : R) (x : V) :
    Orbit.map H f (c • x) = c • Orbit.map H f x := by
  have h : @Commute (AddMonoid.End V) _ (Orbit.map H f : AddMonoid.End V) (root p a M) :=
    AddMonoidHom.ext fun _ => rfl
  exact DFunLike.congr_fun (Coeff.commutes _ (Orbit.polynomial p a M) h c).eq x

theorem natural (x y : Y) (f : M →+ M) (h : ∀ b, y.val b = Orbit.map H f (x.val b)) :
    rows y = Orbit.map H (PTate.map f) (rows x) := by
  apply Subtype.ext
  funext i
  apply PTate.ext
  intro b
  change ((compress y).val b).val i = (Orbit.map H f ((compress x).val b)).val i
  rw [compress_apply,compress_apply,h,linear]

theorem root_smul (x : V) : Coeff.z p a • x = root p a M x :=
  DFunLike.congr_fun (Coeff.realizes_z _ (Orbit.polynomial p a M)) x

theorem shifted (x : Y) : rows (Coeff.z p a • x) = root p a (PTate p M) (rows x) := by
  apply Subtype.ext
  funext i
  apply PTate.ext
  intro b
  change ((compress (Coeff.z p a • x)).val b).val i =
    (root p a M ((compress x).val b)).val i
  rw [compress_apply,compress_apply]
  change ((u⁻¹).val ^ b • (Coeff.z p a • x.val (e*b))).val i = _
  rw [smul_comm,root_smul]

theorem padic (x y : Y) (z : ℤ_[p])
    (h : ∀ b, y.val b = Scalars.repr z b • x.val b) :
    rows y = Orbit.map H (PTate.scale z) (rows x) := by
  apply Subtype.ext
  funext i
  apply PTate.ext
  intro b
  change ((compress y).val b).val i = (Scalars.repr z b • (compress x).val b).val i
  have e' : (compress y).val b = Scalars.repr z (e*b) • (compress x).val b := by
    rw [compress_apply,compress_apply,h,smul_comm]
  rw [e',Scalars.agree z (large b) (PTate.killed (compress x) b)]

end QADuality.Cofinal
#print axioms QADuality.Cofinal.rows
#print axioms QADuality.Cofinal.natural
#print axioms QADuality.Cofinal.shifted
#print axioms QADuality.Cofinal.padic
