import Bridge.NorthSelmer
import Selmer.FibreSubgroupLocal

/-!
# Removing the positive complex at selected silent primes

At a good prime q distinct from p, if Frobenius has no fixed vectors
then the Kummer subspace is zero. Replacing its positive complex by zero
leaves both the raw local image and its image in H¹ unchanged. The
comparison uses the identity map on all global representatives.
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
open ECPoints.Local.Points FibreSubgroup AllPlaces
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s : Set Nat.Primes}
local notation "S" => supQ s
local notation "k" => ZMod p
local notation "V" => Leaf p

variable (hs : Allowed E p s) (M : Prime.Marks s)
local notation "A" => Prime.sites point M
local notation "R" => action E p hs

local notation "Γ" => GKS (supQ s)
local notation "G" => diagram E p hs M
local notation "D" => Curve.residual E p
local notation "Z" => cycles (action E p hs) (𝓝)
local notation "H" => H1 (action E p hs) (𝓝)

section Local

variable {U B : Type} [Group U] [AddCommGroup B] [Module (ZMod p) B]
  {L : U →* Module.End (ZMod p) B} {N : U → Filter U}

lemma silent_precycles (L : U →* Module.End k B) (act : LC₁ N L) :
    localImage (Positive.silent L N) = precycles (⊥ : Submodule k (PlaceH1 L N)) := by
  change ⊥ ⊔ LinearMap.range (ResidualRows.principal L) = _
  rw [bot_sup_eq]
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    let z : placeCycles L N := ⟨_,d0_lc act w,d1_d0 L w⟩
    exact (mem_precycles _ z).mpr ((Submodule.mem_bot _).mpr
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩))
  · rintro ⟨z,hz,rfl⟩
    have h : (placeBoundaries L N).mkQ z = 0 := (Submodule.mem_bot k).mp hz
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero (placeBoundaries L N)).mp h
    exact ⟨w,hw.symm⟩

lemma placeImage_local (P : Positive L N) (act : LC₁ N L) :
    placeImage L N (localImage P) = ArithDual.Audit.Pos P := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨u,hu,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp
      (show z.val ∈ P.u1 ⊔ LinearMap.range (ResidualRows.principal L) from hz)
    let b : placeCycles L N := ⟨_,d0_lc act w,d1_d0 L w⟩
    have et : (z-b).val = u := sub_eq_of_eq_add e.symm
    refine ⟨z-b,show (z-b).val ∈ P.u1 from et.symm ▸ hu,?_⟩
    rw [map_sub,show (placeBoundaries L N).mkQ b = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩,sub_zero]
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,Submodule.mem_sup_left (show z.val ∈ P.u1 from hz),rfl⟩

end Local

/-- The selected primes may include any good primes away from p
where the Frobenius action has no nonzero fixed vector. -/
structure Quiet (q : Nat.Primes) : Prop where
  away : q ≠ p
  good : Ramification.Good E q
  fixed : ∀ x, localRep E p q (North.frob q) x = x → x = 0

variable (W : Set Nat.Primes) {q : Nat.Primes}

lemma quiet_zero (h : Quiet E p q) : kummerSpace E p q = ⊥ := by
  rw [kummer_eq_unramified E p q h.away h.good, unramified_silent E p q h.fixed]

lemma quiet_fixed (h : Quiet E p q) (x : V)
    (hx : ∀ j, ((R).comp (Prime.loc point s q)) j x = x) : x = 0 := by
  rw [action_prime] at hx
  exact h.fixed x (hx _)

lemma quiet_localImage (h : Quiet E p q) :
    localImage (Positive.silent ((R).comp (Prime.loc point s q)) (𝓝)) =
      localImage (positive E p hs q) := by
  rw [positive_image,quiet_zero E p h,action_prime]
  exact silent_precycles p _ (local_lc E p q)

def markedDiagram : Diagram (A) (R) (𝓝) (fun _ => 𝓝) :=
  { diagram E p hs M with
    pos v := if v.val ∈ W then Positive.silent _ _ else (G).pos v }

local notation "J" => markedDiagram E p hs M W

lemma marked_pos (v : s) (h : v.val ∈ W) : (J).pos v = Positive.silent _ _ :=
  ite_eq_left h

lemma marked_other (v : s) (h : v.val ∉ W) : (J).pos v = (G).pos v :=
  ite_eq_right h

lemma marked_zero (v : s) (h : v.val ∈ W) : ((J).pos v).u0 = ⊥ := by
  rw [marked_pos E p hs M W v h]
  rfl

lemma marked_good (hp : p ∈ s) (b : Coordinates p) (v : s) :
    ((J).pos v).Good (volume p b) ((Prime.character hp).comp ((A).loc v)) := by
  by_cases h : v.val ∈ W
  · rw [marked_pos E p hs M W v h]
    exact Positive.silent_good _ _ _ _
  · rw [marked_other E p hs M W v h]
    exact diagram_good E p hs M hp b v

variable (hw : ∀ q ∈ W, Quiet E p q)
include hw

lemma marked_image (v : s) : localImage ((J).pos v) = localImage ((G).pos v) := by
  by_cases h : v.val ∈ W
  · rw [marked_pos E p hs M W v h]
    exact quiet_localImage E p hs (hw _ h)
  · rw [marked_other E p hs M W v h]

lemma marked_place (v : s) : positiveAt (J) v = positiveAt (G) v := by
  have act : LC₁ (𝓝) ((R).comp ((A).loc v)) := by
    rw [show (A).loc v = Prime.loc point s v.val from rfl,action_prime]
    exact local_lc E p v.val
  exact (placeImage_local p ((J).pos v) act).symm.trans
    ((congrArg (placeImage ((R).comp ((A).loc v)) (𝓝)) (marked_image E p hs M W hw v)).trans
      (placeImage_local p ((G).pos v) act))

lemma marked_faithful : FibreSubgroup.Local (J) := by
  intro v
  by_cases h : v.val ∈ W
  · rw [marked_pos E p hs M W v h]
    exact AtPlace.silent (quiet_fixed E p hs (hw _ h))
  · rw [marked_other E p hs M W v h]
    exact diagram_faithful E p hs M v

lemma marked_compare (v : s) : LocalComparison ((J).pos v) := by
  by_cases h : v.val ∈ W
  · rw [marked_pos E p hs M W v h]
    exact LocalComparison.silent (quiet_fixed E p hs (hw _ h))
  · rw [marked_other E p hs M W v h]
    exact diagram_compare E p hs M v

lemma marked_half (odd : 3 ≤ p.val) (v : s) :
    Module.finrank k (HAt (A) (R) (fun _ => 𝓝) v) =
      2 * Module.finrank k (positiveAt (J) v) := by
  rw [marked_place E p hs M W hw]
  exact diagram_half E p hs M odd v

lemma marked_cycles : selmerCycles (J) = selmerCycles (G) := by
  ext z
  exact ⟨fun hz => ⟨hz.1,hz.2.1,fun v => by
      rw [← marked_image E p hs M W hw]; exact hz.2.2 v⟩,
    fun hz => ⟨hz.1,hz.2.1,fun v => by
      rw [marked_image E p hs M W hw]; exact hz.2.2 v⟩⟩

def markedEquiv : GlobalSelmer (J) ≃ₗ[k] GlobalSelmer (G) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (marked_cycles E p hs M W hw)) (by
    ext x
    constructor
    · rintro ⟨z,⟨w,rfl⟩,rfl⟩
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨globalBoundary (J) w,⟨w,rfl⟩,rfl⟩)

lemma markedEquiv_mk (x : selmerCycles (J)) :
    markedEquiv E p hs M W hw (classOfGlobal (J) x) =
      classOfGlobal (G) ((LinearEquiv.ofEq _ _ (marked_cycles E p hs M W hw)) x) := rfl

variable (outside : ∀ q ∉ s, kummerSpace E p q = unramifiedAt E p q)

def markedSelmer : GlobalSelmer (J) ≃ₗ[k] residualSel E p :=
  (markedEquiv E p hs M W hw).trans (selmerEquiv E p hs M outside)

def markedArchive (odd : 3 ≤ p.val) : GlobalSelmer (J) ≃+ (variety E).Sel ℚ p.val :=
  (markedEquiv E p hs M W hw).toAddEquiv.trans (archiveEquiv E p hs M outside odd)

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.marked_half
#print axioms ECPoints.Global.NorthBridge.marked_image
#print axioms ECPoints.Global.NorthBridge.markedArchive
