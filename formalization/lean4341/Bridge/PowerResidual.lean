import Bridge.PowerActual
import Bridge.NorthConditions

/-!
# Arithmetic residual Selmer groups of primitive tuples

The first kernel is the usual E[p]. The geometric Kummer test uses
its diagonal embedding into the actual relative tuples, without a
choice of support or primitive coefficient ring.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6550
set_option synthInstance.maxHeartbeats 165000
namespace ECPoints.Global.NorthBridge.Higher
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Bar ContinuousFibre ResidualRows FibreSubgroup
open ECPoints.RelativeTwist (kernel Tuples translate toTuple)
open ECPoints.Curve ECPoints.Local.Points ECPoints.Local.Unramified
open Function Filter Topology
open scoped Fin.CommRing ECPoints.Tate Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ)
local notation "k" => ZMod p
local notation "N" => p.val^(a+1)
local notation "B" => kernel (pow_succ p.val a)

section Local
variable (q : Nat.Primes) (α : Additive (North.GLoc q) →+ Fin (p.val ^ (a+1)))
local notation "U" => RelativeTwist.action (B) (Curve.localAction E q) α
local notation "L" => localRep E p q

def diag : KummerPreimage.Embedding (L) (U) where
  i := diagonal E p a q
  injective _ _ h := Curve.embed_injective E p q (congrFun (congrArg Subtype.val h) 0)
  act g v := Subtype.ext (funext fun _ => embed_action E p q g v)

abbrev rawSpace := Wild.kummer (diag E p a q α) (𝓝)

def space : Submodule (k) (classesAt E p q) :=
  (AddSubgroup.toZModSubmodule p.val (rawSpace E p a q α)).map
    (archiveEquiv (L)).symm.toLinearMap

lemma mem_space (z : classesAt E p q) :
    z ∈ space E p a q α ↔ archiveEquiv (L) z ∈ rawSpace E p a q α := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change archiveEquiv (L) ((archiveEquiv (L)).symm y) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact hy
  · exact fun h => ⟨_,h,(archiveEquiv _).symm_apply_apply z⟩

lemma space_mk (z : placeCycles (L) (𝓝)) :
    (placeBoundaries _ _).mkQ z ∈ space E p a q α ↔
      Principal (U) (diagonal E p a q ∘ z.val) := by
  rw [mem_space,archiveEquiv_mk]
  exact Wild.mem_kummer (E := diag E p a q α) («N» := (𝓝)) z

lemma principal (z : placeCycles (L) (𝓝)) :
    (placeBoundaries _ _).mkQ z ∈ space E p a q α ↔
      ∃ x : Tuples (B) (localGeom E q), ∀ g i,
        Curve.localAction E q g (x.val (i - α (.ofMul g))) - x.val i =
          localEmbed E p q (z.val g) := by
  rw [space_mk]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,fun g i => ?_⟩
    have he := congrFun (congrArg Subtype.val (congrFun hx g)) i
    change ((U) g x).val i - x.val i = localEmbed E p q (z.val g) at he
    rwa [RelativeTwist.action_apply] at he
  · rintro ⟨x,hx⟩
    refine ⟨x,funext fun g => Subtype.ext (funext fun i => ?_)⟩
    change ((U) g x).val i - x.val i = localEmbed E p q (z.val g)
    rw [RelativeTwist.action_apply,hx]
end Local

def tupleSel (α : Additive North.GQ →+ Fin (N)) : Submodule (k) (residualH1 E p) :=
  withConditions E p fun q => space E p a q (α.comp (MonoidHom.toAdditive (North.loc q)))

variable {s : Set Nat.Primes} (χ : Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))

abbrev absolute : Additive North.GQ →+ Fin (N) := χ.comp (MonoidHom.toAdditive (π s))
def localTest (q : Nat.Primes) := space E p a q (localChar p a χ q)

theorem tupleSel_eq : tupleSel E p a (absolute p a χ) =
    withConditions E p (localTest E p a χ) := by
  unfold tupleSel localTest
  congr 1
  funext q
  congr 1
  apply AddMonoidHom.ext
  intro j
  exact congrArg (fun g => χ (.ofMul g)) (loc_square s q j.toMul)

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.principal
#print axioms ECPoints.Global.NorthBridge.Higher.tupleSel_eq
