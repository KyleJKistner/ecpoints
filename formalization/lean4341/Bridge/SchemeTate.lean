import Bridge.Points
import Bridge.Geometric
import Bridge.Weil

/-!
# Tate data and perfect forms on the points used by SAV

We transfer one geometric realization through the natural equivalence.
The comparison respects the action and the transition maps at every level.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 5000
namespace ECPoints.Curve
open SAV Filter Topology
open OAI.NumberTheory.RankCircuits.XL North
open Selmer.SwitchRing.Frame.Arithmetic TateData

section Kernel
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  (e : M ≃+ N) (u : AddMonoid.End M) (v : AddMonoid.End N)

def kerEquiv (h : ∀ P, e (u P) = v (e P)) : u.ker ≃+ v.ker where
  toEquiv := e.toEquiv.subtypeEquiv (p := fun x => x ∈ u.ker) (q := fun y => y ∈ v.ker)
    (fun P => by
      change u P = 0 ↔ v (e P) = 0
      rw [← h, map_eq_zero_iff e e.injective])
  map_add' P Q := Subtype.ext (map_add e P.val Q.val)

theorem intertwine (h : ∀ P, e (u P) = v (e P)) (n : ℕ) (P : M) :
    e ((u ^ n) P) = (v ^ n) (e P) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ']
    exact (h _).trans (congrArg v ih)

end Kernel

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

abbrev geometric := Bridge.Geo (variety E) ℚ

def compare : geometric E ≃+ Tate.Geom E := points E (AlgebraicClosure ℚ)

theorem compare_action (g : GQ) (P : geometric E) :
    compare E (Bridge.action (variety E) ℚ g P) = Tate.act E g (compare E P) :=
  points_act E (K := ℚ) g P

def residue : (p.val : AddMonoid.End (geometric E)).ker ≃+
    (p.val : AddMonoid.End (Tate.Geom E)).ker :=
  kerEquiv (compare E) _ _ (fun P => by
    rw [AddMonoid.End.natCast_apply, AddMonoid.End.natCast_apply, map_nsmul])

def schemeData : TateData p.val (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
    (Bridge.action (variety E) ℚ) (𝓝) where
  prime := (Tate.data E p).prime
  size := (Tate.data E p).size
  ker := (Tate.data E p).ker
  uniform := (Tate.data E p).uniform
  complete := (Tate.data E p).complete
  orbit := Bridge.orbit (variety E) ℚ
  divisible := Bridge.divisible (variety E) ℚ p.val
  first := (Tate.data E p).first.trans (residue E p).symm

theorem compare_phi (P : geometric E) :
    compare E ((schemeData E p).tower.φ P) = (Tate.data E p).tower.φ (compare E P) := by
  rw [(schemeData E p).phi, (Tate.data E p).phi, map_nsmul]

def compareLevel (n : ℕ) : (schemeData E p).torsion n ≃+ Tate.Level E p n :=
  kerEquiv (compare E) _ _ (intertwine _ _ _ (compare_phi E p) n)

theorem compare_translate (n : ℕ) (g : GK ℚ) (x : (schemeData E p).torsion n) :
    compareLevel E p n ((schemeData E p).translate n g x) =
      (Tate.data E p).translate n g (compareLevel E p n x) :=
  Subtype.ext (compare_action E g x.val)

theorem compare_descend (n : ℕ) (x : (schemeData E p).torsion (n+1)) :
    compareLevel E p n ((schemeData E p).descend n x) =
      (Tate.data E p).descend n (compareLevel E p (n+1) x) :=
  Subtype.ext (compare_phi E p x.val)

def pairing (n : ℕ) : (schemeData E p).torsion n →+
    (schemeData E p).torsion n →+ Tate.C p n :=
  AddMonoidHom.mk' (fun x =>
    ((Tate.levels E p).pair n (compareLevel E p n x)).comp
      (compareLevel E p n).toAddMonoidHom) (by
    intro x y
    ext z
    simp only [map_add, AddMonoidHom.add_apply, AddMonoidHom.comp_apply])

theorem pairing_apply (n : ℕ) (x y : (schemeData E p).torsion n) :
    pairing E p n x y =
      (Tate.levels E p).pair n (compareLevel E p n x) (compareLevel E p n y) := rfl

def schemeLevels : (schemeData E p).WeilLevels (Tate.character p) where
  pair := pairing E p
  alt n x := (Tate.levels E p).alt _ _
  first := by
    obtain ⟨x,y,h⟩ := (Tate.levels E p).first
    obtain ⟨x,rfl⟩ := (compareLevel E p 1).surjective x
    obtain ⟨y,rfl⟩ := (compareLevel E p 1).surjective y
    exact ⟨x,y,h⟩
  step n x y := by
    rw [pairing_apply, pairing_apply, compare_descend, compare_descend]
    exact (Tate.levels E p).step _ _ _
  equiv n g x y := by
    rw [pairing_apply, pairing_apply, compare_translate, compare_translate]
    exact (Tate.levels E p).equiv _ _ _ _

theorem scheme_perfect (n : ℕ) (y : (schemeData E p).torsion n)
    (h : ∀ x, (schemeLevels E p).pair n x y = 0) : y = 0 := by
  apply (compareLevel E p n).injective
  rw [map_zero]
  apply Tate.perfect E p
  intro z
  obtain ⟨x,rfl⟩ := (compareLevel E p n).surjective z
  exact h x

end ECPoints.Curve
#print axioms ECPoints.Curve.schemeLevels
#print axioms ECPoints.Curve.scheme_perfect
#print axioms ECPoints.Curve.schemeData
#print axioms ECPoints.Curve.compare_translate
#print axioms ECPoints.Curve.compare_descend
