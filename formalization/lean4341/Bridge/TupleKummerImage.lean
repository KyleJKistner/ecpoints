import Bridge.TupleAnnihilator

/-!
# The higher twist condition in the archive's continuous H¹

Use the actual integral additive action and the switch archive's
geometric principal subgroup. Its cardinal is computed by the
rational point index and every representative satisfies the exact
annihilator criterion. No local reduction hypothesis occurs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast ECPoints.Tate

open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ArithDual ArithDual.Audit
open scoped Fin.CommRing

open Module
namespace Twist.Higher
open TupleLevel
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (m : ℕ)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "A" => localGeom E q
local notation "M" => Tuples p.val A
local notation "L" => level p.val A m
local notation "W" => source p.val A m
local notation "N" => period p.val m
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E N jQ
local notation "I" => Fin p.val
local notation "U" => localU E p q χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "J" => rho E p q m χ
local notation "b" => unscaled E p q m

def representation : Representation ℤ G L where
  toFun g := (J g).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    change J 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change J (g*h) x = J g (J h x)
    rw [map_mul]
    rfl

local notation "r" => representation E p q m χ
local notation "Z" => FibreSubgroup.cycles r (𝓝)

def embedding : KummerPreimage.Embedding r U where
  i := (level p.val A m).subtype
  injective := Subtype.val_injective
  act := fun _ _ => rfl

def image := Wild.kummer (embedding E p q m χ) (𝓝)

omit [E.IsElliptic] in
lemma mk_mem (z : Z) :
    (boundaries r (𝓝)).mkQ z ∈ image E p q m χ ↔ Kummer E p q m χ z.val := by
  rw [image,Wild.mem_kummer]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,fun g => congrFun hx g⟩,fun ⟨x,hx⟩ => ⟨x,funext hx⟩⟩

omit [E.IsElliptic] in
lemma is_cycle (z : G → L) : z ∈ FibreSubgroup.cycles r (𝓝) ↔ Regular E p q m χ z := by
  constructor
  · intro h
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr h.1,fun g k => ?_⟩
    have ht : J g (z k) - z (g*k) + z g = 0 := congrFun (congrFun h.2 g) k
    rw [sub_add_eq_add_sub,sub_eq_zero] at ht
    exact ht.symm.trans (add_comm _ _)
  · rintro ⟨a,t⟩
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).mp a,?_⟩
    change d1 r z = 0
    funext g k
    change J g (z k) - z (g*k) + z g = 0
    rw [t]
    abel

variable (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

def divisionAt : Wild.Division (0 : ℤ) (𝓝) (embedding E p q m χ) where
  φ := phi E p q ^ m
  onto := by
    have h := onto E p q (Tate.model p).C (Tate.data E p).prime
    induction m with
    | zero => rw [pow_zero]; exact fun y => ⟨y,rfl⟩
    | succ m ih => rw [pow_succ]; exact ih.comp h
  commute g x := (pow_map (U g) (map_pi _ (commute _ _ g)) m x).symm
  orbit := orbit E p q χ lc
  scalar x := by
    rw [zero_smul,map_zero]
    exact x.property
  kernel x hx := ⟨⟨x,hx⟩,rfl⟩
  primary x := ⟨1,by rw [pow_one,zero_smul]⟩

lemma rational_map :
    (divisionAt E p q m χ lc).rationalMap = rationalPhi E p q χ lc ^ m :=
  AddMonoidHom.ext fun x => Subtype.ext (power E p q χ lc m x).symm

def point_equiv :
    Index.cokernel (rationalPhi E p q χ lc ^ m) ≃+ image E p q m χ := by
  rw [← rational_map]
  exact Uniform.imageEquiv (divisionAt E p q m χ lc)

include lc in
theorem image_size :
    Finite (image E p q m χ) ∧ Nat.card (image E p q m χ) =
      p.val ^ ((if q = p then 1 else 0)*m) * Nat.card (Representation.invariants r) := by
  let f := divisionAt E p q m χ lc
  have h := (phi_index E p q χ lc m).2
  rw [← rational_map] at h
  have hf : Finite (Index.cokernel f.rationalMap) := h.1
  refine ⟨Finite.of_equiv _ (Uniform.imageEquiv f).toEquiv,?_⟩
  exact (Nat.card_congr (Uniform.imageEquiv f).toEquiv).symm.trans (h.2.trans
    (congrArg (_ * ·) (Nat.card_congr (Uniform.fixed f).toEquiv).symm))

include lc in
theorem self_dual (hp : 3 ≤ p.val) (hm : m ≠ 0) (z : Z) :
    (boundaries r (𝓝)).mkQ z ∈ image E p q m χ ↔
      ∀ w : Z, (boundaries r (𝓝)).mkQ w ∈ image E p q m χ →
        ∃ c : G → Kˣ, IsLocallyConstant c ∧ (∀ g, c g ^ N = 1) ∧
        ∀ g h, c g * (atPrime p q).act g (c h) / c (g*h) =
          (pairing E p q m (z.val g) (J g (w.val h))).toMul := by
  rw [mk_mem,root_annihilator E p q m χ lc hp hm z.val
    ((is_cycle E p q m χ z.val).mp z.property)]
  constructor
  · exact fun h w hw => h _ ((mk_mem E p q m χ w).mp hw)
  · intro h w hw
    let v : Z := ⟨w,(is_cycle E p q m χ w).mpr (regular E p q m χ lc hw)⟩
    exact h v ((mk_mem E p q m χ v).mpr hw)

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.point_equiv
#print axioms ECPoints.PadicChart.Twist.Higher.image_size
#print axioms ECPoints.PadicChart.Twist.Higher.self_dual
