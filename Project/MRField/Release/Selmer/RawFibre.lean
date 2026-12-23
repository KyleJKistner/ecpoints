import MRField.Release.Selmer.Bar
import MRField.Release.Selmer.Comparison

/-!
# The two blocks of the traced product from evaluated cochains

The positive complex is represented by its image. The actual terms
embed in unrestricted functions on possibly infinite groups. Trace
identities are only used on admissible cochains.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.RawFibre
open Boundary Bar

variable {R V Γ S : Type*} [CommRing R] [StarRing R] [AddCommGroup V]
  [Module R V] [Group Γ] (A : Sites Γ S) (f : Translation.Form R V)
  (L : Γ →* Module.End R V) (χ : Γ →* R)

abbrev One (V : Type*) := (Γ → V) × (∀ v, A.D v → V) × (S → V)
abbrev Two (V : Type*) := (Γ → Γ → V) × (∀ v, A.D v → A.D v → V) × (∀ v, A.D v → V)

def diff (x : One A V) : Two A V :=
  (d1 L x.1, fun v => d1 (L.comp (A.loc v)) (x.2.1 v),
    fun v g => x.1 (A.loc v g) - x.2.1 v g - d0 (L.comp (A.loc v)) (x.2.2 v) g)

def left (z : Two A V) (x : One A V) : A.Top R :=
  (cup21 f L z.1 x.1, fun v =>
    cup11 f (L.comp (A.loc v)) (z.2.2 v) (x.1 ∘ A.loc v) +
    cup20 f (L.comp (A.loc v)) (z.2.1 v) (x.2.2 v))

def right (x : One A V) (z : Two A V) : A.Top R :=
  (cup12 f L x.1 z.1, fun v =>
    cup02 f (L.comp (A.loc v)) (x.2.2 v) (fun g h => z.1 (A.loc v g) (A.loc v h)) -
    cup11 f (L.comp (A.loc v)) (x.2.1 v) (z.2.2 v))


def side (x y : One A V) (v : S) :=
  cup01 f (L.comp (A.loc v)) (x.2.2 v) (y.1 ∘ A.loc v) -
  cup10 f (L.comp (A.loc v)) (x.2.1 v) (y.2.2 v)

def positive (x y : One A V) : A.Local R :=
  fun v => cup11 f (L.comp (A.loc v)) (x.2.1 v) (y.2.1 v)

def cob (a : Γ → Γ → R) (b : ∀ v, A.D v → R) : A.Top R :=
  (s2 χ a, A.restrict₂ a - fun v => s1 (χ.comp (A.loc v)) (b v))

theorem leibniz (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (x y : One A V) :
    left A f L (diff A L x) y - right A f L x (diff A L y) =
      cob A χ (cup11 f L x.1 y.1) (side A f L x y) - (0, positive A f L x y) := by
  apply Prod.ext
  · change _ = s2 χ _ - 0
    rw [sub_zero]
    exact (leibniz11 f L χ sim x.1 y.1).symm
  · funext v g h
    simp only [left, right, diff, positive, cob, s2, side, Sites.restrict₂, cup01, cup10,
      cup02, cup20, cup11, s1, d0, d1, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
      Function.comp_apply, map_sub, map_add, map_mul, Module.End.mul_apply,
      MonoidHom.comp_apply, sub_left, sub_right, f.add, Bar.add_right, sim, mul_sub]
    abel


variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
  {D : X →ₗ[R] Y}

/-- The conditions on the trace involve ordinary compact boundaries
and the product of two positive images. Only the indicated part of
(A.1) is needed. -/
structure Data (A : Sites Γ S) (f : Translation.Form R V)
    (L : Γ →* Module.End R V) (χ : Γ →* R) (D : X →ₗ[R] Y) where
  a : X →ₗ[R] One A V
  b : Y →ₗ[R] Two A V
  faithful : Function.Injective b
  comm : ∀ x, b (D x) = diff A L (a x)
  tr : A.Top R →ₗ[R] R
  sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y
  compact : ∀ x y, tr (cob A χ (cup11 f L (a x).1 (a y).1) (side A f L (a x) (a y))) = 0
  iso : ∀ x y, tr (0, positive A f L (a x) (a y)) = 0

namespace Data
variable {A f L χ} (F : Data A f L χ D)

def P (y : Y) (x : X) := F.tr (left A f L (F.b y) (F.a x))
def Q (x : X) (y : Y) := F.tr (right A f L (F.a x) (F.b y))

theorem chain (x y : X) : F.P (D x) y = F.Q x (D y) := by
  rw [P, Q, F.comm, F.comm, ← sub_eq_zero, ← map_sub, leibniz A f L χ F.sim, map_sub,
    F.compact, F.iso, sub_zero]

theorem P_add1 (x y : Y) (z : X) :
    F.P (x+y) z = F.P x z + F.P y z := by
  unfold P
  rw [map_add, ← map_add F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [left, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [left, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]
    abel

theorem P_add2 (x y : X) (z : Y) :
    F.P z (x+y) = F.P z x + F.P z y := by
  unfold P
  rw [map_add, ← map_add F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [left, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [left, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]
    abel

theorem P_smul1 (r : R) (x : Y) (z : X) :
    F.P (r • x) z = r * F.P x z := by
  unfold P
  rw [map_smul, ← smul_eq_mul, ← map_smul F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [left, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [left, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]

theorem P_smul2 (r : R) (x : X) (z : Y) :
    F.P z (r • x) = star r * F.P z x := by
  unfold P
  rw [map_smul, ← smul_eq_mul, ← map_smul F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [left, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [left, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]

theorem Q_add1 (x y : X) (z : Y) :
    F.Q (x+y) z = F.Q x z + F.Q y z := by
  unfold Q
  rw [map_add, ← map_add F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [right, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [right, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]
    abel

theorem Q_add2 (x y : Y) (z : X) :
    F.Q z (x+y) = F.Q z x + F.Q z y := by
  unfold Q
  rw [map_add, ← map_add F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [right, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [right, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]
    abel

theorem Q_smul1 (r : R) (x : X) (z : Y) :
    F.Q (r • x) z = r * F.Q x z := by
  unfold Q
  rw [map_smul, ← smul_eq_mul, ← map_smul F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [right, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [right, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]

theorem Q_smul2 (r : R) (x : Y) (z : X) :
    F.Q z (r • x) = star r * F.Q z x := by
  unfold Q
  rw [map_smul, ← smul_eq_mul, ← map_smul F.tr]
  apply congrArg F.tr
  apply Prod.ext
  · funext g h k
    simp only [right, cup21, cup12, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, map_add, map_smul, f.add, Bar.add_right, f.smul,
      f.smul_right, smul_eq_mul]
  · funext v g h
    simp only [right, cup11, cup02, cup20, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
      map_add, map_smul, f.add, Bar.add_right, f.smul, f.smul_right, smul_eq_mul,
      mul_add, mul_sub]



/-- Both cup maps and their compatibility are conclusions from the
ordinary action and the two trace vanishings. -/
def cups : Comparison.Cups D where
  P := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (F.P x) (fun y z => F.P_add2 y z x))
    (fun x y => AddMonoidHom.ext (F.P_add1 x y))
  Q := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (F.Q x) (fun y z => F.Q_add2 y z x))
    (fun x y => AddMonoidHom.ext (F.Q_add1 x y))
  pL := F.P_smul1
  pR r x y := F.P_smul2 r y x
  qL := F.Q_smul1
  qR r x y := F.Q_smul2 r y x
  chain := F.chain

end Data
end Selmer.RawFibre

#print axioms Selmer.RawFibre.leibniz
#print axioms Selmer.RawFibre.Data.cups

