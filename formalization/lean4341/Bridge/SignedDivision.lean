import Bridge.ProcyclicAbsoluteSel

/-!
# Kummer division on the geometric signed tuples

A rational zero-sum tuple gives an actual infinite Selmer class using any
geometric division by a power of p. If a multiple of that class is zero,
the same multiple of the original tuple admits a rational division modulo
primary torsion. The coboundary witness can have higher order than its
coboundary, so the torsion correction is retained.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 200000

namespace ECPoints.Global.NorthBridge.Signed
open Selmer KummerPreimage Primitive Bar FibreSubgroup
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL North

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (α : Additive GQ →+ Fin p.val)
local notation "A₀" => absoluteTuples E p
local notation "T₀" => absolutePrimary E p
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α
local notation "U₀" => absoluteTwist E p α
local notation "S₀" => absoluteSelWith E p C α

theorem geometric_division (n : ℕ) (x : A₀) : ∃ y : A₀, p.val ^ n • y = x := by
  let C' := (Tate.model p).C
  let := tupleModule C' p.property (Tate.Geom E)
  let U := tupleModel C' p.property (Tate.Geom E)
  induction n with
  | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := U.divisible (Tate.divisible E p) y
    exact ⟨z,by rw [pow_succ,mul_smul,hz,hy]⟩

omit [E.IsElliptic] in
theorem absolute_orbit (lc : LC₁ (𝓝) (fun g => α (.ofMul g))) (y : A₀) :
    LC₁ (𝓝) (fun g => (U₀) g y) := by
  intro g
  have h : ∀ᶠ t in 𝓝 g, ∀ i, Tate.act E t (y.val i) = Tate.act E g (y.val i) :=
    eventually_all.mpr (fun i => Tate.orbit E (y.val i) g)
  refine ((lc g).and h).mono ?_
  rintro t ⟨ht,he⟩
  apply Subtype.ext
  funext i
  change Tate.act E t (y.val (i - α (.ofMul t))) = Tate.act E g (y.val (i - α (.ofMul g)))
  change α (.ofMul t) = α (.ofMul g) at ht
  rw [ht,he]

theorem absolute_local_all (q : Nat.Primes) (g : GLoc q) (y : A₀) :
    absoluteLocal E p q ((U₀) (loc q g) y) =
      Twist.localU E p q (absoluteChar p α q) g (absoluteLocal E p q y) := by
  have eq : (U₀) (loc q g) y =
      Twist.globalU E p (Tate.model p).C (Tate.model p).complete α (loc q g) y :=
    Subtype.ext (funext fun i =>
      (Twist.globalU_apply E p (Tate.model p).C (Tate.model p).complete α _ y i).symm)
  rw [eq]
  exact Twist.equiv E p q (Tate.model p).C (Tate.model p).complete α g y

theorem absolute_point_class (lc : LC₁ (𝓝) (fun g => α (.ofMul g))) (n : ℕ)
    (y : A₀) (fixed : ∀ g, (U₀) g (p.val ^ n • y) = p.val ^ n • y) :
    letI := M₀
    ∃ z : cycles (H₀) (𝓝), (boundaries (H₀) (𝓝)).mkQ z ∈ (S₀) ∧
      p.val ^ n • z = 0 ∧ ∀ g, (z.val g).val = (U₀) g y - y := by
  let := M₀
  have h (g : GQ) : p.val ^ n • ((U₀) g y - y) = 0 := by
    rw [smul_sub,← map_nsmul,fixed,sub_self]
  let f : GQ → T₀ := fun g => ⟨(U₀) g y - y,n,h g⟩
  have hf (g : GQ) : (f g).val = (U₀) g y - y := rfl
  have h₁ : LC₁ (𝓝) f := by
    intro g
    exact (absolute_orbit E p α lc y g).mono (fun t ht =>
      Subtype.ext ((hf t).trans ((congrArg (fun a => a-y) ht).trans (hf g).symm)))
  have h₂ : d1 (H₀) f = 0 := by
    funext g t
    apply Subtype.ext
    change ((H₀) g (f t)).val - (f (g*t)).val + (f g).val = 0
    rw [absolute_rep_val,hf,hf,hf,map_sub,map_mul]
    change (U₀) g ((U₀) t y) - (U₀) g y - ((U₀) g ((U₀) t y) - y) + ((U₀) g y - y) = 0
    abel
  let z : cycles (H₀) (𝓝) := ⟨f,h₁,h₂⟩
  refine ⟨z,(absolute_mem E p C α z).mpr ?_,?_,hf⟩
  · intro q
    refine ⟨absoluteLocal E p q y,funext fun g => ?_⟩
    change Twist.localU E p q (absoluteChar p α q) g (absoluteLocal E p q y) -
        absoluteLocal E p q y = absoluteLocal E p q (f (loc q g)).val
    rw [hf,map_sub,absolute_local_all]
  · exact Subtype.ext (funext fun g => Subtype.ext (h g))

theorem signed_division (lc : LC₁ (𝓝) (fun g => α (.ofMul g))) (n k : ℕ) :
    letI := M₀
    (∀ z : S₀, p.val ^ n • z = 0 → k • z = 0) →
    ∀ x : A₀, (∀ g, (U₀) g x = x) →
      ∃ w : A₀, (∀ g, (U₀) g w = w) ∧ IsOfFinAddOrder (k • x - p.val ^ n • w) := by
  let := M₀
  intro kill x hx
  obtain ⟨y,rfl⟩ := geometric_division E p n x
  obtain ⟨z,hz,hp,he⟩ := absolute_point_class E p C α lc n y hx
  let Q := (boundaries (H₀) (𝓝)).mkQ
  let a : S₀ := ⟨Q z,hz⟩
  have ha : p.val ^ n • a = 0 := Subtype.ext (show p.val ^ n • Q z = 0 by
    rw [← map_nsmul,hp,map_zero])
  have hk : Q (k • z) = 0 :=
    (map_nsmul Q k z).trans (congrArg Subtype.val (kill a ha))
  obtain ⟨b,hb⟩ := (class_zero (k • z)).mp hk
  refine ⟨k • y - b.val,fun g => ?_,?_⟩
  · have hs : (U₀) g b.val - b.val = k • (z.val g).val :=
      congrArg Subtype.val (congrFun hb g)
    rw [he,smul_sub] at hs
    rw [map_sub,map_nsmul]
    exact sub_eq_sub_iff_sub_eq_sub.mpr hs.symm
  · obtain ⟨r,hr⟩ := b.property
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨p.val ^ r,pow_pos p.property.pos r,?_⟩
    rw [smul_sub (p.val ^ n),smul_comm k (p.val ^ n),sub_sub_cancel,
      smul_comm (p.val ^ r),hr,smul_zero]

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.absolute_point_class
#print axioms ECPoints.Global.NorthBridge.Signed.signed_division
