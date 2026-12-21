import Bridge.NorthResidual
import Bridge.ProcyclicNorth
import Bridge.KummerIsotropic
import Bridge.KummerGood
import Bridge.ResidualSelmer

/-!
# The geometric Kummer diagram on rational prime sites

Take the p-adic embeddings transported from North. The localization
maps then commute exactly, including at retained bad primes. Transport
the geometric Kummer positive complex, its image on raw cochains,
its isotropy and the full local dimension calculation along this equality.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
open ECPoints.Local.Points
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s : Set Nat.Primes}
local notation "S" => supQ s
local notation "k" => ZMod p
local notation "V" => Leaf p

variable (hs : Allowed E p s) (M : Prime.Marks s)
local notation "A" => Prime.sites point M
local notation "R" => action E p hs

variable (q : Nat.Primes)

theorem action_prime :
    (R).comp (Prime.loc point s q) = localRep E p q := by
  apply MonoidHom.ext
  intro g
  change action E p hs (Prime.loc point s q g) = _
  exact (congrArg (action E p hs) (loc_square s q g).symm).trans (action_π E p hs _)

section Transport

variable {G W : Type} [Group G] [AddCommGroup W] [Module (ZMod p) W]
  {L L' : G →* Module.End (ZMod p) W} {N : G → Filter G} (h : L = L') (P : Positive L' N)

def movePositive : Positive L N := h.symm ▸ P

lemma movePositive_zero : (movePositive p h P).u0 = P.u0 := by subst L'; rfl

lemma movePositive_one : (movePositive p h P).u1 = P.u1 := by subst L'; rfl

lemma movePositive_faithful (hP : FibreSubgroup.AtPlace P) :
    FibreSubgroup.AtPlace (movePositive p h P) := by subst L'; exact hP

lemma movePositive_good {f : Translation.Form k W} {χ : G →* k}
    (hP : P.Good f χ) : (movePositive p h P).Good f χ := by subst L'; exact hP

lemma movePositive_rank :
    Module.finrank k (ArithDual.Audit.Pos (movePositive p h P)) =
      Module.finrank k (ArithDual.Audit.Pos P) := by subst L'; rfl

lemma image_full {L : G →* Module.End k W} (Z : Positive L N) (hZ : Z.u0 = ⊤) :
    localImage Z = Z.u1 := by
  apply sup_eq_left.mpr
  rintro _ ⟨x,rfl⟩
  exact Z.low x (by rw [hZ]; trivial)

end Transport

def positive : Positive ((R).comp (Prime.loc point s q)) (𝓝) :=
  movePositive p (action_prime E p hs q) (Curve.kummerCondition E p q)

lemma positive_zero : (positive E p hs q).u0 = ⊤ :=
  movePositive_zero p (action_prime E p hs q) (Curve.kummerCondition E p q)

lemma positive_one : (positive E p hs q).u1 = precycles (kummerSpace E p q) :=
  movePositive_one p (action_prime E p hs q) (Curve.kummerCondition E p q)

lemma positive_image : localImage (positive E p hs q) = precycles (kummerSpace E p q) :=
  (image_full p _ (positive_zero E p hs q)).trans (positive_one E p hs q)

lemma positive_faithful : FibreSubgroup.AtPlace (positive E p hs q) :=
  movePositive_faithful p _ _ (kummer_atPlace E p q)

lemma positive_good (hp : p ∈ s) (b : Coordinates p) :
    (positive E p hs q).Good (volume p b) ((Prime.character hp).comp (Prime.loc point s q)) := by
  rw [Prime.scalar]
  exact movePositive_good p _ _ (kummer_good E p q b)

lemma positive_rank :
    Module.finrank k (ArithDual.Audit.Pos (positive E p hs q)) =
      Module.finrank k (Curve.kummerSpace E p q) := by
  refine (movePositive_rank p (action_prime E p hs q) (Curve.kummerCondition E p q)).trans ?_
  exact congrArg (fun W : Submodule k (classesAt E p q) => Module.finrank k W)
    (Curve.kummer_image E p q)

lemma positive_half (odd : 3 ≤ p.val) :
    Module.finrank k (PlaceH1 ((R).comp (Prime.loc point s q)) (𝓝)) =
      2 * Module.finrank k (ArithDual.Audit.Pos (positive E p hs q)) := by
  rw [positive_rank,action_prime]
  exact kummer_half E p q odd

def diagram : Diagram (A) (R) (𝓝) (fun _ => 𝓝) where
  mul := mul_nhds
  local_mul _ := mul_nhds
  loc v _ := (Prime.continuous_loc point s v.val).continuousAt
  act := (IsLocallyConstant.iff_eventually_eq _).mp (action_lc E p hs)
  pos v := positive E p hs v.val

lemma diagram_faithful : FibreSubgroup.Local (diagram E p hs M) :=
  fun v => positive_faithful E p hs v.val

lemma diagram_good (hp : p ∈ s) (b : Coordinates p) (v : s) :
    ((diagram E p hs M).pos v).Good (volume p b) ((Prime.character hp).comp ((A).loc v)) :=
  positive_good E p hs v.val hp b

lemma diagram_compare (v : s) : LocalComparison ((diagram E p hs M).pos v) :=
  LocalComparison.of_primitive (fun x _ => by
    change x ∈ (positive E p hs v.val).u0
    rw [positive_zero]
    trivial)

lemma diagram_half (odd : 3 ≤ p.val) (v : s) :
    Module.finrank k (HAt (A) (R) (fun _ => 𝓝) v) =
      2 * Module.finrank k (ArithDual.Audit.Pos ((diagram E p hs M).pos v)) :=
  positive_half E p hs v.val odd

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.action_prime
#print axioms ECPoints.Global.NorthBridge.diagram
#print axioms ECPoints.Global.NorthBridge.diagram_good
#print axioms ECPoints.Global.NorthBridge.diagram_half
