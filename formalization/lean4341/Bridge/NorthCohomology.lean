import Bridge.NorthKummer

/-!
# Ordinary H¹ for the geometric representation and retained Kummer conditions

Restriction to the image of a discarded inertia group is zero exactly
for unramified local classes. At retained primes the raw local image
is the entire inverse image of geometric Kummer classes, so the
comparison can be made on representatives without choosing local lifts.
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

section Inflation

variable {L : (GKS (supQ s)) →* Module.End (ZMod p) (Leaf p)}
    {K : North.GQ →* Module.End (ZMod p) (Leaf p)}
    {J : Type} {I : J → Subgroup North.GQ}

theorem image_of_cover (Q : Cover (π s) (𝓝) (𝓝) I)
    (e : ∀ a, K a = L (π s a)) (y : H1 K (𝓝)) :
    (∃ x, pullH L K (π s) Q.cont e x = y) ↔
      ∀ j, onSubgroup K (𝓝) (I j) y = 0 := by
  have h : K = L.comp (π s) := MonoidHom.ext e
  subst K
  exact Q.image_iff y

end Inflation

def inflateCycle : (Z) →ₗ[k] Record.Cycle E p :=
  pullZ (R) (D) (π s) (fun g => (π_continuous s).tendsto g) (fun g => (action_π E p hs g).symm)

def inflate : (H) →ₗ[k] residualH1 E p :=
  pullH (R) (D) (π s) (fun g => (π_continuous s).tendsto g) (fun g => (action_π E p hs g).symm)

theorem inflate_injective : Injective (inflate E p hs) :=
  pullH_injective (R) (D) (π s) _ _ (π_surjective s)

theorem inflate_mk (z : Z) :
    inflate E p hs ((boundaries (R) (𝓝)).mkQ z) =
      (boundaries (D) (𝓝)).mkQ (inflateCycle E p hs z) := rfl

theorem inertia_iff (q : Nat.Primes) (x : residualH1 E p) :
    onSubgroup (D) (𝓝) ((North.inertia q).map (North.loc q)) x = 0 ↔
      restrictAt E p q x ∈ unramifiedAt E p q := by
  obtain ⟨a,rfl⟩ := (boundaries (D) (𝓝)).mkQ_surjective x
  rw [restrictAt_unramified,onSubgroup]
  erw [pullH_mk,class_zero]
  constructor
  · rintro ⟨w,e⟩
    exact ⟨w,fun j hj => (congrFun e ⟨North.loc q j,⟨j,hj,rfl⟩⟩).symm⟩
  · rintro ⟨w,h⟩
    refine ⟨w,?_⟩
    funext g
    obtain ⟨a,ha⟩ := g
    obtain ⟨j,hj,rfl⟩ := ha
    exact (h j hj).symm

def unramifiedOutside (s : Set Nat.Primes) : Submodule k (residualH1 E p) :=
  ⨅ q : {q : Nat.Primes // q ∉ s}, (unramifiedAt E p q.val).comap (restrictAt E p q.val)

theorem outside_iff (x : residualH1 E p) :
    x ∈ unramifiedOutside E p s ↔ ∀ q ∉ s, restrictAt E p q x ∈ unramifiedAt E p q := by
  rw [unramifiedOutside,Submodule.mem_iInf]
  exact ⟨fun h q hq => h ⟨q,hq⟩,fun h q => h q.val q.property⟩

theorem inflate_range :
    LinearMap.range (inflate E p hs) = unramifiedOutside E p s := by
  ext x
  rw [outside_iff]
  exact (image_of_cover p (L := R) (cover s) (fun g => (action_π E p hs g).symm) x).trans
    ⟨fun h q hq => (inertia_iff E p q x).mp (h ⟨q,hq⟩),
      fun h q => (inertia_iff E p q.val x).mpr (h q.val q.property)⟩

def h1Equiv : (H) ≃ₗ[k] unramifiedOutside E p s :=
  (LinearEquiv.ofInjective (inflate E p hs) (inflate_injective E p hs)).trans
    (LinearEquiv.ofEq _ _ (inflate_range E p hs))

lemma h1Equiv_val (x : H) : (h1Equiv E p hs x).val = inflate E p hs x := rfl

theorem inflate_at (z : Z) (v : s) :
    (restrictedCycle E p v.val (inflateCycle E p hs z)).val =
      z.val ∘ (A).loc v := by
  funext g
  exact congrArg z.val (loc_square s v.val g)

theorem retained_iff (z : Z) (v : s) :
    z.val ∘ (A).loc v ∈ localImage ((G).pos v) ↔
      restrictAt E p v.val (inflate E p hs ((boundaries (R) (𝓝)).mkQ z)) ∈
        kummerSpace E p v.val := by
  rw [inflate_mk,restrictAt_mk,← mem_precycles,inflate_at E p hs M]
  exact (congrArg (fun U : Submodule k (North.GLoc v.val → V) =>
    z.val ∘ (A).loc v ∈ U) (positive_image E p hs v.val)).to_iff

theorem selmer_iff (z : Z) :
    z.val ∈ selmerCycles (G) ↔ ∀ q ∈ s,
      restrictAt E p q (inflate E p hs ((boundaries (R) (𝓝)).mkQ z)) ∈ kummerSpace E p q :=
  ⟨fun h q hq => (retained_iff E p hs M z ⟨q,hq⟩).mp (h.2.2 ⟨q,hq⟩),
    fun h => ⟨z.property.1,z.property.2,fun v =>
      (retained_iff E p hs M z v).mpr (h v.val v.property)⟩⟩

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.inflate_range
#print axioms ECPoints.Global.NorthBridge.selmer_iff
