import Bridge.PowerLocalNilpotent
import Bridge.PowerLocalTame

/-!
# The effective-prime lemma in the signed frame, without a basis condition

Assume the geometric decomposition used by the archive at a good
ramified place has zero free rank. For any nonzero residual fixed
space, the actual positive image in continuous H¹ is transverse to
the unramified subgroup or equals it, according to the root test.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.PowerLocal
open Selmer Cyclo KummerPreimage KummerControl SwitchRing Frame Primitive
open Selmer.SwitchRing.Frame.Arithmetic
open OAI.NumberTheory.RankCircuits.XL North Gal
open PrimePowerSwitch Additive
open scoped Matrix Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (d : ℕ)
  (χ : Additive GQ →+ Fin (p.val^(d+1)))
local notation "M" => Coef.standard p.val d
local notation "C" => Coef.Model.C (M)
local notation "B" => ordinary E p (M)
local notation "L" => MonoidHom.comp (integral (signedFrame E p d χ)) (loc q)
local notation "R" => MonoidHom.comp (Frame.action (signedFrame E p d χ) (Cyclo.Data.ρ (C))) (loc q)
local notation "Q" => localLevel E p q d χ

theorem ordinary_reduction (g : GQ) :
    (C).ρ.mapMatrix ((B) g) = (Tate.rep E p).bar.rho g := by
  rw [← ordinary_bar]
  ext i j
  exact PrimePowerSwitch.residue_f (C) (Tate.data E p)
    (coefficient (Tate.data E p) (C) (M).complete)
    (matrices (Tate.data E p).action (Tate.data E p).basis g i j)

theorem signed_residual (g : GLoc q) (x : Fin 2 → ZMod p) :
    (R) g x = (Tate.rep E p).bar.rho (loc q g) *ᵥ x := by
  obtain ⟨y,rfl⟩ := (Q).onto x
  have h := (Q).act g y
  change (Q).p ((L) g y) = (R) g ((Q).p y) at h
  rw [← h,action_local,← ordinary_reduction E p d]
  change (C).ρ ∘ (star (C).u ^ label q χ g • ((B) (loc q g) *ᵥ y)) =
    (((B) (loc q g)).map (C).ρ) *ᵥ ((C).ρ ∘ y)
  funext i
  rw [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,twist_residue,one_mul,
    RingHom.map_mulVec]

variable {r : ℕ} (hr : r ≤ d) (hp : 3 ≤ p.val)

include hr hp in
theorem ordinary_nilpotent (g : GQ)
    (h : ((Tate.rep E p).bar.rho g - 1)*((Tate.rep E p).bar.rho g - 1) = 0) :
    let U := Matrix.toLin' ((B) g - 1)
    ∀ x, ∃ y, U (U x) = (C).π^(p.val^r+1) • y := by
  let T := Tate.data E p
  let f := coefficient T (C) (M).complete
  let A := matrices T.action T.basis g - 1
  have he : (B) g - 1 = f.mapMatrix A := by
    unfold A
    rw [map_sub,map_one]; rfl
  have hz : PadicInt.toZMod.mapMatrix (A * A) = 0 := by
    unfold A T
    rw [map_mul,map_sub,map_one,ordinary_bar,h]
  intro U x
  have e : U (U x) = f.mapMatrix (A*A) *ᵥ x := by
    unfold U
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec,he,map_mul]
  have hd (i : Fin 2) : (p.val : (M).A) ∣ (U (U x)) i := by
    rw [e,Matrix.mulVec_apply,dotProduct]
    apply Finset.dvd_sum
    intro k _
    apply dvd_mul_of_dvd_left
    have h₀ := (Bridge.residue p.val ((A*A) i k)).mp (congrFun (congrFun hz i) k)
    have h₁ := map_dvd f h₀
    rw [map_natCast] at h₁
    exact h₁
  choose y hy using fun i => precision_dvd (C) rfl (M).primitive hp hr (hd i)
  exact ⟨y,funext hy⟩

variable (hne : q ≠ p) (good : Ramification.Good E q)
  (lc : LC₁ (𝓝) (fun g => χ (ofMul g)))
  (card : Nat.card (projectedInertia q χ) = p.val^(d+1-r))
  (f : GLoc q) (hf : Froben q f)
  {V D : Type*} [AddCommGroup V] [AddCommGroup D] [Module (Coef.standard p.val d).A D]
  {H : GLoc q →* Module.End (Coef.standard p.val d).A D} {geom : GLoc q →* AddMonoid.End V}
  {W : Tower (Coef.standard p.val d).C.π
    ((integral (signedFrame E p d χ)).comp (loc q)) (𝓝) geom}
  {B' : Embedding H geom} {P : W.Points B'}
  (Δ : P.Decomposition) (rank : Fintype.card Δ.U = 0)

include hne good hr hp card hf lc rank in
/-- At q with nonzero residual fixed space, the signed geometric local
condition obeys the effective-prime test. No triangularity, determinant,
dimension, or infinite Kummer vanishing hypothesis is needed. -/
theorem abelian_effective
    (fixed : ∃ v, v ≠ 0 ∧ (Tate.rep E p).bar.rho (loc q f) *ᵥ v = v) :
    Criterion (inertia q) (Δ.positive (Q))
      (((C).u ^ label q χ f)^(p.val^(d+1-r)) = 1) := by
  by_cases ht : (Tate.rep E p).bar.rho (loc q f) = 1
  · exact signed_criterion E p q d χ hne good hr hp card f hf Δ rank (.inl ht)
  have hn := square_zero _ (determinant_one p q d χ lc hne hr card E hf) fixed
  have nil := ordinary_nilpotent E p d hr hp (loc q f) hn
  have he : p.val^(d+1) = p.val^r * p.val^(d+1-r) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have hm := pow_pos p.property.pos (d+1-r)
  have hs := Nat.pow_lt_pow_right p.property.one_lt (show r < d+1 by omega)
  rw [order_test (C) he hm (M).primitive]
  obtain ⟨hl,τ,hτ,hgen⟩ := inertia_labels q χ he hm hs card
  have htame (x : Two → (M).A) : (L) τ x = star (C).u ^ (p.val^r) • x := by
    rw [action_inertia E p q d χ hne good τ hτ,hgen]
  have hram (u : GLoc q) (hu : u ∈ inertia q) :
      ∃ b : ℕ, ∀ x, (L) u x = star (C).u ^ (p.val^r*b) • x := by
    obtain ⟨b,hb⟩ := hl u hu
    exact ⟨b,fun x => by rw [action_inertia E p q d χ hne good u hu,hb]⟩
  have nz : (R) f ≠ 1 := by
    intro e
    apply ht
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← signed_residual E p q d χ f,e,Matrix.one_mulVec]
    rfl
  let U := Matrix.toLin' ((B) (loc q f) - 1)
  have hF (x) : (L) f x = star (C).u ^ label q χ f • (U x+x) := by
    unfold U
    rw [action_local,Matrix.toLin'_apply,Matrix.sub_mulVec,Matrix.one_mulVec,sub_add_cancel]
  exact nilpotent_criterion (C) rfl (M).primitive hp hr U (label q χ f) nil f τ
    (Curve.arithmetic_degree q f hf).generates hτ (Q) (fun _ => rfl)
    hram htame Δ rank hF nz

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.signed_residual
#print axioms ECPoints.PowerLocal.abelian_effective
