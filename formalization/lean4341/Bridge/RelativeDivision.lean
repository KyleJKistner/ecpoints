import Bridge.RelativeSelmer

/-!
# Relative Kummer division on projected tuples

To control the relative rank it suffices to divide the projection of a
tuple. First divide the individual coordinates, then apply the integral
projector. Its scalar factor is the size of the subgroup B.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

namespace ECPoints.RelativeTwist
open Function

variable {D : Type} [AddCommGroup D] (B : AddSubgroup D) [Fintype B]
open Selmer KummerPreimage Primitive Bar FibreSubgroup AllPlaces
open Filter Topology
open ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) (χ : Additive GQ →+ D)
local notation "U₁" => action B (Tate.act E) χ
local notation "X" => Tuples B (Tate.Geom E)

local notation "T" => torsion B E p
local notation "L" => rep B E p χ
local notation "S" => sel B E p χ

variable [Finite D]

theorem absolute_orbit (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (y : X) :
    LC₁ (𝓝) (fun g => (U₁) g y) := by
  intro g
  have h : ∀ᶠ t in 𝓝 g, ∀ i, Tate.act E t (y.val i) = Tate.act E g (y.val i) :=
    eventually_all.mpr (fun i => Tate.orbit E (y.val i) g)
  refine ((lc g).and h).mono ?_
  rintro t ⟨ht,he⟩
  apply Subtype.ext
  funext i
  change χ (.ofMul t) = χ (.ofMul g) at ht
  exact (action_apply B (Tate.act E) χ t y i).trans (by rw [action_apply,ht,he])

theorem absolute_point_class (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (n : ℕ)
    (y : X) (fixed : ∀ g, (U₁) g (p.val ^ n • y) = p.val ^ n • y) :
    ∃ z : cycles (L) (𝓝), (boundaries (L) (𝓝)).mkQ z ∈ (S) ∧
      p.val ^ n • z = 0 ∧ ∀ g, (z.val g).val = (U₁) g y - y := by
  have h (g : GQ) : p.val ^ n • ((U₁) g y - y) = 0 := by
    rw [smul_sub,← map_nsmul,fixed,sub_self]
  let f : GQ → T := fun g => ⟨(U₁) g y - y,n,h g⟩
  have hf (g : GQ) : (f g).val = (U₁) g y - y := rfl
  have h₁ : LC₁ (𝓝) f := by
    intro g
    exact (absolute_orbit B E χ lc y g).mono (fun t ht =>
      Subtype.ext ((hf t).trans ((congrArg (fun a => a-y) ht).trans (hf g).symm)))
  have h₂ : d1 (L) f = 0 := by
    funext g t
    apply Subtype.ext
    change ((L) g (f t)).val - (f (g*t)).val + (f g).val = 0
    rw [rep_val,hf,hf,hf,map_sub,map_mul]
    change (U₁) g ((U₁) t y) - (U₁) g y - ((U₁) g ((U₁) t y) - y) + ((U₁) g y - y) = 0
    abel
  let z : cycles (L) (𝓝) := ⟨f,h₁,h₂⟩
  refine ⟨z,(mem_sel B E p χ z).mpr ?_,?_,hf⟩
  · intro q
    refine ⟨atPlace B E q y,funext fun g => ?_⟩
    change RelativeTwist.localAction B E χ q g (atPlace B E q y) -
        atPlace B E q y = atPlace B E q (f (loc q g)).val
    rw [hf,map_sub,local_compatible]
  · exact Subtype.ext (funext fun g => Subtype.ext (h g))

variable [E.IsElliptic]

omit [Finite D] in
theorem project_division (n : ℕ) (v : D → Tate.Geom E) :
    ∃ y : X, p.val ^ n • y = project B v := by
  have hd (x : Tate.Geom E) : ∃ y, p.val ^ n • y = x := by
    induction n with
    | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := Tate.divisible E p y
      exact ⟨z,by rw [pow_succ,mul_smul,hz,hy]⟩
  choose w hw using fun i => hd (v i)
  exact ⟨project B w,(map_nsmul (project B) _ w).symm.trans (congrArg (project B) (funext hw))⟩

theorem signed_division (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (n k : ℕ) :
    (∀ z : S, p.val ^ n • z = 0 → k • z = 0) →
    ∀ v : D → Tate.Geom E, (∀ g, (U₁) g (project B v) = project B v) →
      ∃ w : X, (∀ g, (U₁) g w = w) ∧ IsOfFinAddOrder (k • project B v - p.val ^ n • w) := by
  intro kill v hx
  obtain ⟨y,hy⟩ := project_division B E p n v
  rw [← hy] at hx ⊢
  obtain ⟨z,hz,hp,he⟩ := absolute_point_class B E p χ lc n y hx
  let Q := (boundaries (L) (𝓝)).mkQ
  let a : S := ⟨Q z,hz⟩
  have ha : p.val ^ n • a = 0 := Subtype.ext (show p.val ^ n • Q z = 0 by
    rw [← map_nsmul,hp,map_zero])
  have hk : Q (k • z) = 0 :=
    (map_nsmul Q k z).trans (congrArg Subtype.val (kill a ha))
  obtain ⟨b,hb⟩ := (class_zero (k • z)).mp hk
  refine ⟨k • y - b.val,fun g => ?_,?_⟩
  · have hs : (U₁) g b.val - b.val = k • (z.val g).val :=
      congrArg Subtype.val (congrFun hb g)
    rw [he,smul_sub] at hs
    rw [map_sub,map_nsmul]
    exact sub_eq_sub_iff_sub_eq_sub.mpr hs.symm
  · obtain ⟨r,hr⟩ := b.property
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨p.val ^ r,pow_pos p.property.pos r,?_⟩
    rw [smul_sub (p.val ^ n),smul_comm k (p.val ^ n),sub_sub_cancel,
      smul_comm (p.val ^ r),hr,smul_zero]

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.absolute_point_class
#print axioms ECPoints.RelativeTwist.signed_division
