import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel

/-!
# Fibre differential and the compact support cup product in degrees one and two

For (A.1) and (A.3) the raw inputs are ordinary differentials, restriction,
the positive map, biadditive cups and the trace. Only the local *scalar*
terms have any truncation built in. The Leibniz computation holds on every
pair of degree-one triples. For the transposition calculation on cycles we
use the relevant ordinary cup-one identities, separately from Leibniz.
-/

set_option autoImplicit false

namespace Selmer.FibreCup

universe u v

/-- One cochain group, with its additive structure. -/
structure Term where
  carrier : Type u
  [group : AddCommGroup carrier]

attribute [instance] Term.group
instance : CoeSort Term (Type u) := ⟨Term.carrier⟩

/-- Ordinary low-degree input. The representation terms are global `C`,
positive `U` and full local `L`. The scalar terms are global `G` and local
`S`. In particular `l11` already includes the local scalar projections. -/
structure Data (R : Type v) [AddCommGroup R] where
  C1 : Term.{u}
  C2 : Term.{u}
  U1 : Term.{u}
  U2 : Term.{u}
  L0 : Term.{u}
  L1 : Term.{u}
  L2 : Term.{u}
  G2 : Term.{u}
  G3 : Term.{u}
  S1 : Term.{u}
  S2 : Term.{u}
  dC : C1 →+ C2
  dU : U1 →+ U2
  d0 : L0 →+ L1
  d1 : L1 →+ L2
  dG : G2 →+ G3
  dS : S1 →+ S2
  res1 : C1 →+ L1
  res2 : C2 →+ L2
  inc1 : U1 →+ L1
  inc2 : U2 →+ L2
  resG : G2 →+ S2
  g11 : C1 →+ C1 →+ G2
  g12 : C1 →+ C2 →+ G3
  g21 : C2 →+ C1 →+ G3
  l01 : L0 →+ L1 →+ S1
  l10 : L1 →+ L0 →+ S1
  l02 : L0 →+ L2 →+ S2
  l11 : L1 →+ L1 →+ S2
  l20 : L2 →+ L0 →+ S2
  trace : G3 × S2 →+ R
  d_res : ∀ c, d1 (res1 c) = res2 (dC c)
  d_inc : ∀ u, d1 (inc1 u) = inc2 (dU u)
  res_cup : ∀ c c', resG (g11 c c') = l11 (res1 c) (res1 c')
  leibnizG : ∀ c c', dG (g11 c c') = g21 (dC c) c' - g12 c (dC c')
  leibniz01 : ∀ h a, dS (l01 h a) = l11 (d0 h) a + l02 h (d1 a)
  leibniz10 : ∀ a h, dS (l10 a h) = l20 (d1 a) h - l11 a (d0 h)
  isotropic : ∀ u v, l11 (inc1 u) (inc1 v) = 0
  trace_boundary : ∀ g s, trace (dG g, resG g - dS s) = 0

private def biadd {A B Z : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
    (f : A → B → Z) (left : ∀ x x' y, f (x+x') y = f x y + f x' y)
    (right : ∀ x y y', f x (y+y') = f x y + f x y') : A →+ B →+ Z :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (f x) (right x))
    (fun x x' => AddMonoidHom.ext (left x x'))

namespace Data

variable {R : Type*} [AddCommGroup R] (D : Data R)

abbrev One := D.C1 × D.U1 × D.L0
abbrev Two := D.C2 × D.U2 × D.L1
abbrev K2 := D.G2 × D.S1
abbrev K3 := D.G3 × D.S2

/-- The differential (A.1) on degree-one triples. -/
def d : D.One →+ D.Two :=
  AddMonoidHom.mk' (fun x => (D.dC x.1, D.dU x.2.1,
    D.res1 x.1 - D.inc1 x.2.1 - D.d0 x.2.2)) (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
      congr 1
      congr 1
      abel)

/-- Scalar compact support has no positive source. -/
def boundary : D.K2 →+ D.K3 :=
  AddMonoidHom.mk' (fun z => (D.dG z.1, D.resG z.1 - D.dS z.2)) (by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    congr 1
    abel)

/-- Formula (A.3) in bidegree (1,1), before applying the compact differential. -/
def cup11 : D.One →+ D.One →+ D.K2 :=
  biadd (fun x y => (D.g11 x.1 y.1,
    D.l01 x.2.2 (D.res1 y.1) - D.l10 (D.inc1 x.2.1) y.2.2))
    (by intros; simp [add_sub_add_comm])
    (by intros; simp [add_sub_add_comm])

/-- The local sign is positive for a degree-two first argument. -/
def cup21 : D.Two →+ D.One →+ D.K3 :=
  biadd (fun x y => (D.g21 x.1 y.1,
    D.l11 x.2.2 (D.res1 y.1) + D.l20 (D.inc2 x.2.1) y.2.2))
    (by intros; simp [add_add_add_comm])
    (by intros; simp [add_add_add_comm])

/-- The local sign is negative for a degree-one first argument. -/
def cup12 : D.One →+ D.Two →+ D.K3 :=
  biadd (fun x y => (D.g12 x.1 y.1,
    D.l02 x.2.2 (D.res2 y.1) - D.l11 (D.inc1 x.2.1) y.2.2))
    (by intros; simp [add_sub_add_comm])
    (by intros; simp [add_sub_add_comm])

def P21 : D.Two →+ D.One →+ R := D.cup21.compr₂ D.trace
def P12 : D.One →+ D.Two →+ R := D.cup12.compr₂ D.trace

/-- The signed Leibniz rule with values in compact cochains. -/
theorem leibniz (x y : D.One) :
    D.cup21 (D.d x) y - D.cup12 x (D.d y) = D.boundary (D.cup11 x y) := by
  apply Prod.ext
  · exact (D.leibnizG x.1 y.1).symm
  · change D.l11 (D.res1 x.1 - D.inc1 x.2.1 - D.d0 x.2.2) (D.res1 y.1)
        + D.l20 (D.inc2 (D.dU x.2.1)) y.2.2 -
      (D.l02 x.2.2 (D.res2 (D.dC y.1))
        - D.l11 (D.inc1 x.2.1) (D.res1 y.1 - D.inc1 y.2.1 - D.d0 y.2.2)) =
      D.resG (D.g11 x.1 y.1) -
        D.dS (D.l01 x.2.2 (D.res1 y.1) - D.l10 (D.inc1 x.2.1) y.2.2)
    simp only [map_sub, AddMonoidHom.sub_apply, D.res_cup, D.leibniz01,
      D.leibniz10, D.d_res, D.d_inc, D.isotropic]
    abel

/-- The traced chain identity, with neither input assumed to be a cycle. -/
theorem chain (x y : D.One) : D.P21 (D.d x) y = D.P12 x (D.d y) := by
  apply sub_eq_zero.mp
  change D.trace (D.cup21 (D.d x) y) - D.trace (D.cup12 x (D.d y)) = 0
  rw [← map_sub, D.leibniz]
  exact D.trace_boundary _ _

end Data

variable {R : Type v} [AddCommGroup R] {D : Data.{u,v} R}

/-- The next ordinary differentials and the cochain-map identities, needed
only for the verification of square-zero and for cycles in degree two. -/
structure Next (D : Data.{u,v} R) where
  C3 : Term.{u}
  U3 : Term.{u}
  L3 : Term.{u}
  dC : D.C2 →+ C3
  dU : D.U2 →+ U3
  d2 : D.L2 →+ L3
  res3 : C3 →+ L3
  inc3 : U3 →+ L3
  d_res : ∀ c, d2 (D.res2 c) = res3 (dC c)
  d_inc : ∀ u, d2 (D.inc2 u) = inc3 (dU u)
  ddC : ∀ c, dC (D.dC c) = 0
  ddU : ∀ u, dU (D.dU u) = 0
  dd0 : ∀ h, D.d1 (D.d0 h) = 0
  dd1 : ∀ h, d2 (D.d1 h) = 0

namespace Next

variable (N : Next D)

abbrev Three := N.C3 × N.U3 × D.L2

def d : D.Two →+ N.Three :=
  AddMonoidHom.mk' (fun y => (N.dC y.1, N.dU y.2.1,
    D.res2 y.1 - D.inc2 y.2.1 - D.d1 y.2.2)) (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
      congr 1
      congr 1
      abel)

/-- The signs of the shifted local differential give a complex. -/
theorem d_d (x : D.One) : N.d (D.d x) = 0 := by
  change (N.dC (D.dC x.1), N.dU (D.dU x.2.1),
    D.res2 (D.dC x.1) - D.inc2 (D.dU x.2.1) -
      D.d1 (D.res1 x.1 - D.inc1 x.2.1 - D.d0 x.2.2)) = (0,0,0)
  rw [N.ddC, N.ddU, map_sub, map_sub, D.d_res, D.d_inc, N.dd0, sub_zero, sub_self]

end Next

/-- The ordinary homotopy between the cup and the graded transpose,
in the three bidegrees used below. These identities are on all ordinary
cochains, before imposing the fibre cycle conditions.
The two additive coefficient conjugations act on the scalar outputs. -/
structure CupOne {D : Data R} (N : Next D) where
  adjG : D.G3 →+ D.G3
  adjS : D.S2 →+ D.S2
  HG : D.C1 →+ D.C2 →+ D.G2
  HG22 : D.C2 →+ D.C2 →+ D.G3
  HG13 : D.C1 →+ N.C3 →+ D.G3
  H02 : D.L0 →+ D.L2 →+ D.S1
  H11 : D.L1 →+ D.L1 →+ D.S1
  H12 : D.L1 →+ D.L2 →+ D.S2
  H03 : D.L0 →+ N.L3 →+ D.S2
  H21 : D.L2 →+ D.L1 →+ D.S2
  global_flip : ∀ c e, D.g12 c e + adjG (D.g21 e c) =
    D.dG (HG c e) + HG22 (D.dC c) e - HG13 c (N.dC e)
  local_flip02 : ∀ h z, D.l02 h z + adjS (D.l20 z h) =
    D.dS (H02 h z) + H12 (D.d0 h) z + H03 h (N.d2 z)
  local_flip11 : ∀ a k, D.l11 a k - adjS (D.l11 k a) =
    D.dS (H11 a k) + H21 (D.d1 a) k - H12 a (D.d1 k)
  restriction : ∀ c e, D.resG (HG c e) = H12 (D.res1 c) (D.res2 e)
  positive : ∀ u v, H12 (D.inc1 u) (D.inc2 v) = 0

namespace CupOne

variable {N : Next D} (H : CupOne N)

/-- The conjugation on scalar compact cochains. -/
def adjoint (z : D.K3) : D.K3 := (H.adjG z.1, H.adjS z.2)

/-- Keep the local coboundary in the calculation. Here `h` and `k` are
the two local primitives. -/
def primitive (x : D.One) (y : D.Two) : D.K2 :=
  (H.HG x.1 y.1, H.H11 (D.res1 x.1) y.2.2 -
    H.H02 x.2.2 (D.inc2 y.2.1) - D.l01 x.2.2 y.2.2)

private theorem local_flip (a b : D.L1) (a' b' : D.L2) (h : D.L0) (k : D.L1)
    (ha : D.d1 a = 0) (hb' : N.d2 b' = 0)
    (hh : D.d0 h = a - b) (hk : D.d1 k = a' - b') (hp : H.H12 b b' = 0) :
    D.l02 h a' - D.l11 b k + H.adjS (D.l11 k a + D.l20 b' h) =
      H.H12 a a' - D.dS (H.H11 a k - H.H02 h b' - D.l01 h k) := by
  have exchange : D.l02 h a' - D.l11 b k =
      D.l02 h b' - D.l11 a k + D.dS (D.l01 h k) := by
    rw [D.leibniz01, hh, hk, map_sub, AddMonoidHom.sub_apply, map_sub]
    abel
  calc
    _ = (D.l02 h b' + H.adjS (D.l20 b' h)) -
        (D.l11 a k - H.adjS (D.l11 k a)) + D.dS (D.l01 h k) := by
          rw [exchange, map_add]
          abel
    _ = _ := by
      rw [H.local_flip02, H.local_flip11, hh, hk, hb', ha]
      simp only [map_sub, AddMonoidHom.sub_apply, hp, map_zero, AddMonoidHom.zero_apply]
      abel

/-- On cycles the product plus its graded adjoint is an explicit compact
coboundary. This equality is established before taking any trace. -/
theorem transpose_boundary {x : D.One} {y : D.Two} (hx : D.d x = 0) (hy : N.d y = 0) :
    D.cup12 x y + H.adjoint (D.cup21 y x) = D.boundary (H.primitive x y) := by
  have hc : D.dC x.1 = 0 := congrArg Prod.fst hx
  have he : N.dC y.1 = 0 := congrArg Prod.fst hy
  have hv : N.dU y.2.1 = 0 := congrArg (fun z => z.2.1) hy
  have hh : D.d0 x.2.2 = D.res1 x.1 - D.inc1 x.2.1 :=
    (sub_eq_zero.mp (show D.res1 x.1 - D.inc1 x.2.1 - D.d0 x.2.2 = 0 from
      congrArg (fun z => z.2.2) hx)).symm
  have hk : D.d1 y.2.2 = D.res2 y.1 - D.inc2 y.2.1 :=
    (sub_eq_zero.mp (show D.res2 y.1 - D.inc2 y.2.1 - D.d1 y.2.2 = 0 from
      congrArg (fun z => z.2.2) hy)).symm
  apply Prod.ext
  · simpa only [hc, he, map_zero, AddMonoidHom.zero_apply, add_zero, sub_zero] using!
      H.global_flip x.1 y.1
  · have hs := H.local_flip (D.res1 x.1) (D.inc1 x.2.1) (D.res2 y.1) (D.inc2 y.2.1)
      x.2.2 y.2.2 (by rw [D.d_res, hc, map_zero])
      (by rw [N.d_inc, hv, map_zero]) hh hk (H.positive _ _)
    rw [← H.restriction] at hs
    exact hs

/-- Conjugation of the trace is used only for the indicated cycles. -/
theorem skew_cycles [Star R] {x : D.One} {y : D.Two} (hx : D.d x = 0) (hy : N.d y = 0)
    (tr : D.trace (H.adjoint (D.cup21 y x)) = star (D.P21 y x)) :
    D.P12 x y = -star (D.P21 y x) := by
  apply eq_neg_of_add_eq_zero_left
  change D.trace (D.cup12 x y) + star (D.P21 y x) = 0
  rw [← tr, ← map_add, H.transpose_boundary hx hy]
  exact D.trace_boundary _ _

end CupOne

section Projection

variable {K : Type*} [CommRing K] [StarRing K]

namespace Data
variable (F : Data K)

/-- The two blocks of the skew projection (A.4), with `t` a half. -/
def skew21 (t : K) (y : F.Two) (x : F.One) :=
  t * (F.P21 y x - star (F.P12 x y))

def skew12 (t : K) (x : F.One) (y : F.Two) :=
  t * (F.P12 x y - star (F.P21 y x))

/-- Skew projection preserves the chain identity on all triples. -/
theorem skew_chain (t : K) (x y : F.One) :
    F.skew21 t (F.d x) y = F.skew12 t x (F.d y) := by
  rw [skew21, skew12, F.chain, F.chain]

theorem skew_adjoint {t : K} (half : t + t = 1) (x : F.One) (y : F.Two) :
    F.skew12 t x y = -star (F.skew21 t y x) := by
  have h : star t + star t = 1 := by rw [← star_add, half, star_one]
  have fixed : star t = t := by
    calc
      star t = star t * (t + t) := by rw [half, mul_one]
      _ = (star t + star t) * t := by rw [mul_add, add_mul]
      _ = t := by rw [h, one_mul]
  rw [skew12, skew21, StarMul.star_mul, fixed, star_sub, star_star,
    ← neg_mul, neg_sub, mul_comm]

end Data

/-- The new blocks agree with the old blocks on cycles. In particular
skew projection leaves any residual cohomology pairing unchanged. -/
theorem CupOne.projection_cycles {F : Data K} {N : Next F} (H : CupOne N)
    {t : K} (half : t + t = 1) {x : F.One} {y : F.Two}
    (hx : F.d x = 0) (hy : N.d y = 0)
    (tr : F.trace (H.adjoint (F.cup21 y x)) = star (F.P21 y x)) :
    F.skew21 t y x = F.P21 y x ∧ F.skew12 t x y = F.P12 x y := by
  have h12 := H.skew_cycles hx hy tr
  have h21 : F.skew21 t y x = F.P21 y x := by
    rw [Data.skew21, h12, star_neg, star_star, sub_neg_eq_add, mul_add,
      ← add_mul, half, one_mul]
  exact ⟨h21, by rw [F.skew_adjoint half, h21, h12]⟩

end Projection
end Selmer.FibreCup

#print axioms Selmer.FibreCup.Next.d_d
#print axioms Selmer.FibreCup.Data.leibniz
#print axioms Selmer.FibreCup.Data.chain
#print axioms Selmer.FibreCup.CupOne.transpose_boundary
#print axioms Selmer.FibreCup.Data.skew_chain
#print axioms Selmer.FibreCup.CupOne.projection_cycles
