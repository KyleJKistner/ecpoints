import Bridge.PowerLocalQuotient

/-!
# Effective primes for the actual geometric primitive twist

At an active retained place we use the precise decomposition defining
Higher.chartResidual. Its free rank is zero by the local point lattice
away from p. No local comparison or pairing hypothesis is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL North Gal
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global.NorthBridge
open Selmer Cyclo KummerPreimage KummerControl Primitive
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline)
open ECPoints.PrimePowerSwitch
open scoped Matrix Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val^(d+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val^(d+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (M : Global.Prime.Marks s) (v : s)
local notation "q" => v.val

local notation "D₀" => tateData E p hp good
local notation "j" => Global.Prime.loc point s (q)
local notation "A" => Higher.matrix E p d hp good K χ
local notation "C" => K.C
local notation "c" => coefficient (D₀) (C) K.complete
local notation "Z" => matrices (TateData.action (D₀)) (TateData.basis (D₀))
local notation "B" => baseMatrices (TateData.action (D₀)) (TateData.basis (D₀)) (c)
local notation "L" => MonoidHom.comp (integral (A)) (j)
local notation "R" => MonoidHom.comp (Frame.action (A) (Data.ρ (C))) (j)

local notation "η" => inflated p d χ
local notation "S" => Global.Prime.sites point M
local notation "D" => Higher.data E p d hp good K χ lc
local notation "T" => Higher.frame E p d hp good K χ lc
local notation "act₀" => Higher.act E p d hp good K χ lc
local notation "X" => Higher.chart E p d hp good K χ lc (q)
local notation "Q" => Tower.Place.localLevel (atResidue (C) (A)) (j)
local notation "Y" => Higher.chartResidual E p d hp good K χ lc M v

theorem divisible_mulVec (U : Matrix Two Two ℤ_[p])
    (hu : PadicInt.toZMod.mapMatrix U = 0)
    (x : Two → K.A) (i : Two) :
    (p.val : K.A) ∣ ((c).mapMatrix U *ᵥ x) i := by
  rw [Matrix.mulVec_apply,dotProduct]
  apply Finset.dvd_sum
  intro k _
  apply dvd_mul_of_dvd_left
  have h₀ := (Bridge.residue p.val (U i k)).mp (congrFun (congrFun hu i) k)
  have h₁ := map_dvd (c) h₀
  rw [map_natCast] at h₁
  exact h₁

variable (hne : v.val ≠ p) (hq : Ramification.Good E v.val) {r : ℕ}
  (hr : r ≤ d) (odd : 3 ≤ p.val)
  (card : Nat.card (projectedInertia v.val (inflated p d χ)) = p.val^(d+1-r))
  (f : GLoc v.val) (hf : Froben v.val f)

local notation "F" => MonoidHom.comp (B) (j)

include hne hq hr odd card hf in
theorem chart_effective
    (fixed : ∃ x, x ≠ 0 ∧ (Tate.rep E p).bar.rho (North.loc (q) f) *ᵥ x = x) :
    Criterion (inertia (q)) (Y) (((C).u ^ label (q) (η) f)^(p.val^(d+1-r)) = 1) := by
  let := tupleOrder (C) (D₀) (rfl : p.val^(d+1) = p.val^(d+1)) K.primitive
    (unramifiedPoints E s)
  let Δ := Global.PowerLocal.chartDecomposition («A» := S) (O := fun _ => 𝓝)
    (C) (A) (D) (T) (act₀) v (X)
  have rank : Fintype.card Δ.U = 0 := by
    exact (Global.PowerLocal.chartRank («A» := S) (O := fun _ => 𝓝)
      (C) (A) (D) (T) (act₀) v (X)).trans (ite_eq_right
        (show v.val.val ≠ p.val from fun h => hne (Subtype.ext h)))
  have he : p.val^(d+1) = p.val^r * p.val^(d+1-r) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have hm := pow_pos p.property.pos (d+1-r)
  have hs := Nat.pow_lt_pow_right p.property.one_lt (show r < d+1 by omega)
  rw [order_test (C) he hm K.primitive]
  obtain ⟨hl,τ,hτ,hgen⟩ := inertia_labels (q) (η) he hm hs card
  have htame (x : Two → K.A) : (L) τ x = star (C).u ^ (p.val^r) • x := by
    rw [quotient_scalar E p d hp good K χ (q) hne hq τ hτ,hgen]
  have hram (u : GLoc (q)) (hu : u ∈ inertia (q)) :
      ∃ b : ℕ, ∀ x, (L) u x = star (C).u ^ (p.val^r*b) • x := by
    obtain ⟨b,hb⟩ := hl u hu
    exact ⟨b,fun x => by rw [quotient_scalar E p d hp good K χ (q) hne hq u hu,hb]⟩
  have gen := (Curve.arithmetic_degree (q) f hf).generates
  let U := (Z) ((j) f) - 1
  have e : (F) f - 1 = (c).mapMatrix U := by
    unfold U
    rw [map_sub,map_one]
    rfl
  by_cases ht : (Tate.rep E p).bar.rho (North.loc (q) f) = 1
  · apply width_two_criterion (C) rfl K.primitive odd hr f τ gen hτ (Q) (fun _ => rfl)
      hram htame Δ rank ((F) f).mulVec (label (q) (η) f)
      (quotient_action E p d hp good K χ (q) f)
    intro x i
    have hz : PadicInt.toZMod.mapMatrix U = 0 := by
      unfold U
      rw [map_sub,map_one,quotient_bar,ht,sub_self]
    have h := divisible_mulVec E p d hp good K U hz x i
    rw [← e,Matrix.sub_mulVec,Matrix.one_mulVec] at h
    exact h
  have hn := square_zero _ (determinant_one p (q) d (η) (inflated_lc p d χ lc)
    hne hr card E hf) fixed
  have hz : PadicInt.toZMod.mapMatrix (U*U) = 0 := by
    unfold U
    rw [map_mul,map_sub,map_one,quotient_bar,hn]
  have nz : (R) f ≠ 1 := by
    intro h
    apply ht
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← quotient_residual E p d hp good K χ (q) f,h,Matrix.one_mulVec]
    rfl
  let V := Matrix.toLin' ((F) f - 1)
  have nil (x) : ∃ y, V (V x) = (C).π^(p.val^r+1) • y := by
    have eq : V (V x) = (c).mapMatrix (U*U) *ᵥ x := by
      unfold V
      rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec,e,map_mul]
    rw [eq]
    choose y hy using fun i => precision_dvd (C) rfl K.primitive odd hr
      (divisible_mulVec E p d hp good K _ hz x i)
    exact ⟨y,funext hy⟩
  have hF (x) : (L) f x = star (C).u ^ label (q) (η) f • (V x+x) := by
    unfold V
    rw [quotient_action,Matrix.toLin'_apply,Matrix.sub_mulVec,Matrix.one_mulVec,sub_add_cancel]
    rfl
  exact nilpotent_criterion (C) rfl K.primitive odd hr V (label (q) (η) f) nil f τ
    gen hτ (Q) (fun _ => rfl) hram htame Δ rank hF nz

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.chart_effective
