import MRField.Release.Selmer.Boundary
import MRField.Release.Selmer.Pairing

/-!
# Infinitesimal representation and the signed coefficient pairing

Use the explicit free-extension model W + ε W. Its dual-number form
is linear on the left and conjugate-linear on the right. In the
infinitesimal action the sign belongs to the inverse twist. The
similitude is unchanged exactly as needed for scalar compact support
when the additive direction is fixed by conjugation.
-/
set_option autoImplicit false
namespace Selmer.Jet
open DualNumber Frobenius Boundary
open scoped Selmer.Pairing

def V (_R W : Type*) := W × W

variable {R W Γ ι : Type*}

def mk (R : Type*) (x y : W) : V R W := (x, y)

variable [AddCommGroup W]

instance : AddCommGroup (V R W) := inferInstanceAs (AddCommGroup (W × W))

def fst : V R W →+ W := AddMonoidHom.fst W W
def snd : V R W →+ W := AddMonoidHom.snd W W
def incl (R : Type*) : W →+ V R W := AddMonoidHom.mk' (fun x => mk R x 0)
  (by intro x y; change (x + y, (0 : W)) = (x, 0) + (y, 0); exact Prod.ext rfl (zero_add _).symm)

@[simp] theorem fst_mk (x y : W) : fst (mk R x y) = x := rfl
@[simp] theorem snd_mk (x y : W) : snd (mk R x y) = y := rfl
@[simp] theorem fst_incl (x : W) : fst (incl R x) = x := rfl
@[simp] theorem snd_incl (x : W) : snd (incl R x) = 0 := rfl

@[ext] theorem ext {x y : V R W} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  Prod.ext h k

variable [CommRing R] [Module R W]

instance : SMul R[ε] (V R W) where
  smul r w := mk R (r.fst • fst w) (r.fst • snd w + r.snd • fst w)

@[simp] theorem fst_smul (r : R[ε]) (w : V R W) : fst (r • w) = r.fst • fst w := rfl
@[simp] theorem snd_smul (r : R[ε]) (w : V R W) :
    snd (r • w) = r.fst • snd w + r.snd • fst w := rfl

instance : Module R[ε] (V R W) where
  add_smul r s x := by apply ext <;> simp [add_smul]; abel
  zero_smul x := by apply ext <;> simp
  smul_zero r := by apply ext <;> simp
  smul_add r x y := by apply ext <;> simp [smul_add]; abel
  one_smul x := by apply ext <;> simp
  mul_smul r s x := by
    apply ext <;> simp [DualNumber.snd_mul, add_smul, smul_add, mul_smul]; abel

theorem decomp (v : V R W) : incl R (fst v) + (ε : R[ε]) • incl R (snd v) = v := by
  apply ext <;> simp

theorem mk_eq (x y : W) : incl R x + (ε : R[ε]) • incl R y = mk R x y :=
  decomp (mk R x y)

@[simp] theorem eps_incl (x : W) : (ε : R[ε]) • incl R x = mk R 0 x := by
  apply ext <;> simp


variable [StarRing R] [Group Γ] {f : Translation.Form R W}
  (c : Cochain f Γ ι) (d : Direction Γ R)

private def act (g : Γ) : Module.End R[ε] (V R W) where
  toFun x := mk R (c.L g (fst x)) (c.L g (snd x) - d.ψ g • c.L g (fst x))
  map_add' x y := by apply ext <;> simp [smul_add]; abel
  map_smul' r x := by
    apply ext
    · simp
    · simp only [RingHom.id_apply, snd_mk, snd_smul, fst_smul, map_add, map_smul, fst_mk,
        smul_sub]
      rw [smul_comm (d.ψ g) r.fst]
      abel

def L : Γ →* Module.End R[ε] (V R W) where
  toFun := act c d
  map_one' := by
    have h : d.ψ 1 = 0 := by
      have h := d.add 1 1
      rw [mul_one] at h
      exact (add_left_cancel (h.symm.trans (add_zero _).symm))
    apply LinearMap.ext
    intro x
    apply ext <;> simp [act,h]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact twist_mul c d g h x

@[simp] theorem fst_L (g : Γ) (w : V R W) :
    fst (L c d g w) = c.L g (fst w) := rfl
@[simp] theorem snd_L (g : Γ) (w : V R W) :
    snd (L c d g w) = c.L g (snd w) - d.ψ g • c.L g (fst w) := rfl

theorem L_eq_twist (g : Γ) (w : V R W) : (L c d g w : W × W) = twist c d g w := rfl

theorem L_incl (g : Γ) (x : W) :
    L c d g (incl R x) = mk R (c.L g x) (-(d.ψ g • c.L g x)) := by
  apply ext <;> simp

def chi : Γ →* R[ε] :=
  (TrivSqZeroExt.inlHom R R).toMonoidHom.comp c.χ

@[simp] theorem fst_chi (g : Γ) : (chi c g).fst = c.χ g := rfl
@[simp] theorem snd_chi (g : Γ) : (chi c g).snd = 0 := rfl
@[simp] theorem star_chi (g : Γ) : star (chi c g) = chi c g := by
  apply TrivSqZeroExt.ext <;> simp [c.χ_star]


def form (f : Translation.Form R W) : Translation.Form R[ε] (V R W) where
  pair x y :=
    (f.pair (fst x) (fst y), f.pair (snd x) (fst y) - f.pair (fst x) (snd y))
  add x y z := by
    apply TrivSqZeroExt.ext
    · exact f.add _ _ _
    · change f.pair (snd x + snd y) (fst z) - f.pair (fst x + fst y) (snd z) =
        (f.pair (snd x) (fst z) - f.pair (fst x) (snd z)) +
        (f.pair (snd y) (fst z) - f.pair (fst y) (snd z))
      rw [f.add, f.add]
      abel
  smul r x y := by
    apply TrivSqZeroExt.ext
    · exact f.smul _ _ _
    · refine Eq.trans ?_ (DualNumber.snd_mul r
        (f.pair (fst x) (fst y), f.pair (snd x) (fst y) - f.pair (fst x) (snd y))).symm
      simp only [fst_smul,snd_smul,f.add,f.smul,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk]
      ring
  skew x y := by
    apply TrivSqZeroExt.ext
    · exact f.skew _ _
    · change f.pair (snd y) (fst x) - f.pair (fst y) (snd x) =
        - -star (f.pair (snd x) (fst y) - f.pair (fst x) (snd y))
      rw [f.skew (fst x) (snd y), f.skew (snd x) (fst y), star_sub, neg_neg]
      abel

@[simp] theorem fst_pair (f : Translation.Form R W) (x y : V R W) :
    ((form f).pair x y).fst = f.pair (fst x) (fst y) := rfl
@[simp] theorem snd_pair (f : Translation.Form R W) (x y : V R W) :
    ((form f).pair x y).snd = f.pair (snd x) (fst y) - f.pair (fst x) (snd y) := rfl

theorem pair_incl (f : Translation.Form R W) (x y : W) :
    (form f).pair (incl R x) (incl R y) = TrivSqZeroExt.inl (f.pair x y) := by
  apply TrivSqZeroExt.ext <;> simp

private theorem sub_left (f : Translation.Form R W) (x y z : W) :
    f.pair (x-y) z = f.pair x z - f.pair y z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← f.add, sub_add_cancel]

private theorem sub_right (f : Translation.Form R W) (x y z : W) :
    f.pair z (x-y) = f.pair z x - f.pair z y := by
  rw [f.skew (x-y) z, sub_left, star_sub, f.skew x z, f.skew y z]
  abel

theorem sim (real : ∀ g, star (d.ψ g) = d.ψ g) (g : Γ) (x y : V R W) :
    (form f).pair (L c d g x) (L c d g y) = chi c g * (form f).pair x y := by
  apply TrivSqZeroExt.ext
  · simp [c.sim]
  · simp only [snd_pair, fst_L, snd_L, DualNumber.snd_mul, fst_chi, snd_chi, fst_pair,
      sub_left, sub_right, f.smul, f.smul_right, c.sim, real]
    ring

end Selmer.Jet

#print axioms Selmer.Jet.decomp
#print axioms Selmer.Jet.L
#print axioms Selmer.Jet.form
#print axioms Selmer.Jet.sim

