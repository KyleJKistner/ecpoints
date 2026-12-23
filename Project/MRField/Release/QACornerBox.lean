import MRField.Release.QACornerAction

/-!
# From proper-vertex data to the two coefficient modules

The input called Facets is exactly the integral part of the construction.
The finite projections supply only the two coefficient levels, with no
squarefree action required of the caller.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace QACorner
open Finset MRChecks MRChecks.Action MRChecks.Interpolation MRChecks.Power
open MRChecks.Cochains MRChecks.Expansion

structure Facets {ι R : Type} [DecidableEq ι] [CommRing R]
    (π : R) (z : ι) (J : Finset ι) (G U : Type)
    [Group G] [AddCommGroup U] [Module R U] where
  out : z ∉ J
  regular : regular π U
  a : G → ι → R
  law : ∀ g h i, a (g*h) i = a g i + a h i + π * a g i * a h i
  base : G → Module.End R U
  raw : G → Finset ι → U
  missing : ∀ g, raw g (insert z J) = 0
  proper : ∀ g h, ∀ I ⊂ insert z J,
    factor π (a g) I (z::J.toList) • base g (eval π (raw h) I) -
      eval π (raw (g*h)) I + eval π (raw g) I ∈ multiples π (#J+2) U

variable {ι R G U U' V W T T' : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {F' : Facets π z J G U'} {s : R →+* ZMod p}

def Facets.digit (F : Facets π z J G U) (s : R →+* ZMod p) (g : G) (i : ι) :=
  s (F.a g i)

theorem Facets.add (F : Facets π z J G U) (hs : s π = 0) (g h : G) :
    F.digit s (g*h) = F.digit s g + F.digit s h := by
  funext i
  simp [Facets.digit,F.law,hs]

structure Levels (F : Facets π z J G U) (s : R →+* ZMod p) (V T : Type)
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] where
  zero : s π = 0
  red : U →+ V
  smul : ∀ c x, red (c • x) = s c • red x
  hi : U →+ T
  kills : ∀ x ∈ multiples π (#J+2) U, hi x = 0
  low : ∀ g x, red (F.base g x) = g • red x
  upper : ∀ g x, g • hi x =
    hi (factor π (F.a g) (insert z J) (z::J.toList) • F.base g x)

variable [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    [AddCommGroup T'] [DistribMulAction G T'] (Y : Levels F' s W T')

namespace Levels

abbrev oldAction : DistribMulAction G (Poly.Coeff J V) :=
  Poly.action J (F.digit s) (F.add X.zero)

omit [DistribMulAction G V] in
theorem change_scalar (s : R →+* ZMod p) (a : ι → R) (l : List ι) (v : Finset ι → V) :
    letI : Module R V := Module.compHom V s
    act (0 : R) a l v = act (0 : ZMod p) (s ∘ a) l v := by
  let : Module R V := Module.compHom V s
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext H
    rw [act,act,ih]
    simp only [adjust,zero_mul,add_zero,one_smul]
    rfl

/-- Specialize the expansion using only the two coefficient projections. -/
abbrev box :
    letI := X.oldAction
    Box π z J G (ZMod p) (Poly.Coeff J V) T := by
  letI := X.oldAction
  letI : Module R V := Module.compHom V s
  exact {
    out := F.out
    U := U
    V := V
    regular := F.regular
    killed := fun v => by change s π • v = 0; rw [X.zero,zero_smul]
    scalar := s
    zero := X.zero
    red := { X.red with map_smul' := X.smul }
    pack := Poly.pack J
    read := Poly.read J
    unique := fun _ _ h => Poly.ext h
    coeff := fun v _ h => Poly.coeff v h
    respects := fun H _ d u => ZMod.map_smul (Poly.read J H) (s d) u
    hi := X.hi
    kills := X.kills
    a := F.a
    law := F.law
    base := F.base
    old_action := by
      intro g v H h
      change Poly.read J H (Poly.rotate J (F.digit s) g
        (Poly.pack J (X.red ∘ v))) = act (0 : R) (F.a g) J.toList
          (fun I => X.red (F.base g (v I))) H
      rw [Poly.rotate,Poly.coeff _ h,change_scalar s]
      refine Poly.congr (J := J) _ (fun _ _ => rfl) ?_ h
      intro I hi
      rw [Poly.coeff _ hi,X.low]
      rfl
    upper_action := X.upper
    raw := F.raw
    missing := F.missing
    proper := F.proper }

theorem read_action (g : G) (x : Poly.Coeff J V) (I : Finset ι) (hi : I ⊆ J) :
    letI := X.oldAction
    X.box.read I (g • x) = act 0 (F.digit s g) J.toList (fun H => g • X.box.read H x) I :=
  Poly.coeff (act 0 (F.digit s g) J.toList (fun H => g • Poly.read J H x)) hi

/-- Every scalar old cup is equivariant. The condition on the slopes is
only imposed on J and uses the two residual characters. -/
theorem equivariant [DistribMulAction G (ZMod p)] (B : V →+ W →+ ZMod p)
    (eq : Equivariant G B) (opp : ∀ g i, i ∈ J → F'.digit s g i = -F.digit s g i)
    (I : Finset ι) (hi : I ⊆ J) :
    letI := X.oldAction
    letI := Y.oldAction
    Equivariant G (entry X.box Y.box B I) := by
  let ax := X.oldAction
  let ay := Y.oldAction
  intro g x y
  let a := fun H => g • X.box.read H x
  let b := fun H => g • Y.box.read H y
  have step : entry X.box Y.box B I (g • x) (g • y) =
      Local.top B I (act 0 (F.digit s g) J.toList a) (act 0 (F'.digit s g) J.toList b) := by
    rw [entry_apply,Local.top]
    refine sum_congr rfl fun H h => ?_
    rw [X.read_action g x H ((mem_powerset.mp h).trans hi),
      Y.read_action g y _ (sdiff_subset.trans hi)]
  refine Eq.trans ?_ step.symm
  rw [Poly.dual B I J.toList _ _ (fun i h => opp g i (mem_toList.mp h)),
    entry_apply,Finset.smul_sum,Local.top]
  exact sum_congr rfl fun _ _ => eq g _ _

end Levels
end QACorner
#print axioms QACorner.Levels.box
#print axioms QACorner.Levels.equivariant
#print axioms QACorner.Levels.read_action
