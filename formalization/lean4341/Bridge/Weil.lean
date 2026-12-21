import Bridge.Tate
import OAI.NumberTheory.RankCircuits.XL.Reef.Token

/-!
# Finite alternating forms on the actual p-power torsion

The pairing uses the determinant of lifts through OpenAI's compatible grid.
We verify all five requirements of the archived WeilLevels interface.
This is a choice of compatible forms, without fixed normalization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ECPoints.Tate

open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Selmer.SwitchRing.Frame.Arithmetic TateData
open WeierstrassCurve
open scoped Matrix

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)

abbrev Level := (data E p).torsion n
abbrev C := coeff p.val ℤ_[p] n
abbrev reduce := proj p.val ℤ_[p] n

theorem power (P : Geom E) :
    ((data E p).tower.φ ^ n) P = (p.val ^ n : ℕ) • P := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    change (data E p).tower.φ (((data E p).tower.φ ^ i) P) = _
    rw [(data E p).phi,ih,pow_succ',mul_smul]

def atLevel : Lane p →+ Level E p n :=
  ((grid E p).node n).codRestrict _ (fun v =>
    AddMonoidHom.mem_ker.mpr ((power E p n _).trans ((grid E p).kill n v)))

theorem onto : Function.Surjective (atLevel E p n) := by
  intro P
  obtain ⟨v,hv⟩ := (grid E p).full n P.val
    ((power E p n P.val).symm.trans (AddMonoidHom.mem_ker.mp P.property))
  exact ⟨v,Subtype.ext hv⟩

def vector : Level E p n →+ Vec (C p n) :=
  let f : Lane p →+ Vec (C p n) :=
    { toFun := fun v i => reduce p n (v i)
      map_zero' := funext fun _ => map_zero _
      map_add' x y := funext fun _ => map_add _ _ _ }
  (atLevel E p n).liftOfSurjective (onto E p n) ⟨f, fun v hv => by
    have hz : (grid E p).node n v = 0 := congrArg Subtype.val hv
    rw [← map_zero ((grid E p).node n), (grid E p).node_eq] at hz
    funext i
    change reduce p n (v i) = 0
    rw [← map_zero (reduce p n),proj_eq,← Auto.residue_eq_iff]
    exact congrFun hz i⟩

theorem vector_node (v : Lane p) (i : Fin 2) :
    vector E p n (atLevel E p n v) i = reduce p n (v i) := by
  simp [vector]

theorem node_eq (v w : Lane p) :
    atLevel E p n v = atLevel E p n w ↔
      ∀ i, reduce p n (v i) = reduce p n (w i) := by
  rw [Subtype.ext_iff]
  change (grid E p).node n v = (grid E p).node n w ↔ _
  rw [(grid E p).node_eq,funext_iff]
  exact forall_congr' fun i =>
    (Auto.residue_eq_iff p n _ _).trans (proj_eq _ _ _ _ _).symm

def pair : Level E p n →+ Level E p n →+ C p n :=
  AddMonoidHom.mk' (fun P => AddMonoidHom.mk' (fun Q =>
    vector E p n P 0 * vector E p n Q 1 - vector E p n P 1 * vector E p n Q 0)
    (by intro x y; simp only [map_add, Pi.add_apply]; ring))
    (by
      intro x y
      ext z
      simp only [AddMonoidHom.mk'_apply, map_add, Pi.add_apply, AddMonoidHom.add_apply]
      ring)

theorem pair_node (v w : Lane p) :
    pair E p n (atLevel E p n v) (atLevel E p n w) = reduce p n (Jet.area v w) := by
  simp only [pair,AddMonoidHom.mk'_apply,vector_node,Jet.area,map_sub,map_mul]

theorem descends (v : Lane p) :
    (data E p).descend n (atLevel E p (n+1) v) = atLevel E p n v :=
  Subtype.ext (((data E p).phi _).trans ((grid E p).compat n v).symm)

theorem translates (g : GQ) (v : Lane p) :
    (data E p).translate n g (atLevel E p n v) =
      atLevel E p n ((rep E p).rho g *ᵥ v) :=
  Subtype.ext ((grid E p).action g n v)

def character : GQ →* ℤ_[p] :=
  (Units.coeHom ℤ_[p]).comp (cycl p)

theorem equivariant (g : GQ) (x y : Level E p n) :
    pair E p n ((data E p).translate n g x) ((data E p).translate n g y) =
      reduce p n (character p g) * pair E p n x y := by
  obtain ⟨v,rfl⟩ := onto E p n x
  obtain ⟨w,rfl⟩ := onto E p n y
  rw [translates, translates, pair_node, pair_node, ← map_mul]
  apply congrArg (reduce p n)
  change _ = (cycl p g : ℤ_[p]) * _
  rw [← (rep E p).det g]
  simp only [Jet.area,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

theorem perfect (y : Level E p n) (h : ∀ x, pair E p n x y = 0) : y = 0 := by
  obtain ⟨v,rfl⟩ := onto E p n y
  rw [← map_zero (atLevel E p n), node_eq]
  have hv (w : Lane p) := (pair_node E p n w v).symm.trans (h (atLevel E p n w))
  intro i
  fin_cases i
  · simpa [Jet.area] using hv ![0,1]
  · simpa [Jet.area] using hv ![1,0]

theorem first_nonzero :
    ∃ x y, pair E p 1 x y ≠ 0 := by
  refine ⟨atLevel E p 1 ![1,0], atLevel E p 1 ![0,1], ?_⟩
  rw [pair_node,← map_zero (reduce p 1)]
  intro h
  have hd := (proj_eq p.val ℤ_[p] 1 _ 0).mp h
  have hf := (Bridge.residue p.val 1).mpr (by simpa [Jet.area] using hd)
  rw [map_one] at hf
  exact one_ne_zero hf

def levels : (data E p).WeilLevels (character p) where
  pair := pair E p
  alt n x := by
    obtain ⟨v,rfl⟩ := onto E p n x
    rw [pair_node,Jet.area,mul_comm (v 0),sub_self,map_zero]
  first := first_nonzero E p
  step n x y := by
    obtain ⟨v,rfl⟩ := onto E p (n+1) x
    obtain ⟨w,rfl⟩ := onto E p (n+1) y
    rw [descends,descends,pair_node,pair_node,lower_proj]
  equiv := equivariant E p

end ECPoints.Tate
#print axioms ECPoints.Tate.levels
#print axioms ECPoints.Tate.perfect
