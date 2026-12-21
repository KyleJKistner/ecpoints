import Bridge.PowerReplacementProjectedMode

/-!
# Every complex frequency is one bounded Kummer mode

The multiplicative readings are paired with additive characters by the
same convention as in the marked Fourier estimates. The resulting
integer vector vanishes outside the finite label support.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

open ECPoints.Curve.Record
variable (p : Nat.Primes) (k : ℕ) (B : PrimeSet)
local notation "N₀" => p.val ^ (k+1)
local notation "A₀" => Multiplicative (ZMod (N₀))
local notation "R" => Reading p (k+1) B
variable (σ : QB →ₐ[ℚ] ℂ) (ψ : Frequency (Reading p (k+1) B))

def realization : R →* ℂ where
  toFun z := ψ (Additive.ofMul z)
  map_one' := ψ.map_zero_eq_one
  map_mul' x y := ψ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)

def axis (i : B) : R := Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (N₀)))

theorem axis_pow (i : B) (x : A₀) :
    axis p k B i ^ x.toAdd.val = Pi.mulSingle i x := by
  funext j
  rw [Pi.pow_apply,axis]
  by_cases he : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  · rw [Pi.mulSingle_eq_of_ne he,Pi.mulSingle_eq_of_ne he,one_pow]

theorem axis_period (i : B) : axis p k B i ^ (N₀) = 1 := by
  funext j
  rw [Pi.pow_apply,Pi.one_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,toAdd_one]

theorem axis_value (i : B) :
    ∃ e : ℕ, e < (N₀) ∧
      σ (zeta (N₀)) ^ e = realization p k B ψ (axis p k B i) := by
  have h : realization p k B ψ (axis p k B i) ^ (N₀) = 1 := by
    rw [← map_pow,axis_period,map_one]
  exact ((primitive_zeta (NeZero.ne (N₀))).map_of_injective σ.injective)
    |>.eq_pow_of_pow_eq_one h

def Represents (u : Nat.Primes → ℕ) : Prop :=
  ∀ z : R, ψ (Additive.ofMul z) =
    σ (∏ i : B, (zeta (N₀) ^ (z i).toAdd.val) ^ u i.val)

theorem represents :
    ∃ u : Nat.Primes → ℕ, (∀ v, u v < (N₀)) ∧ (∀ v ∉ B, u v = 0) ∧
      Represents p k B σ ψ u := by
  choose e he hv using axis_value p k B σ ψ
  let u : Nat.Primes → ℕ := fun v => if hv : v ∈ B then e ⟨v,hv⟩ else 0
  refine ⟨u,?_,?_,?_⟩
  · intro v
    by_cases h : v ∈ B
    · rw [show u v = e ⟨v,h⟩ from dite_eq_left h]
      exact he ⟨v,h⟩
    · rw [show u v = 0 from dite_eq_right h]
      exact pow_pos p.property.pos _
  · exact fun v h => dite_eq_right h
  · intro z
    change realization p k B ψ z = _
    calc
      _ = realization p k B ψ (∏ i : B, Pi.mulSingle i (z i)) :=
        congrArg _ (Finset.univ_prod_mulSingle z).symm
      _ = _ := by
        rw [map_prod,map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hui : u i.val = e i := dite_eq_left i.property
        rw [← axis_pow p k B i (z i),map_pow,← hv,hui,pow_right_comm,map_pow,map_pow]

theorem nonzero_mode {u : Nat.Primes → ℕ} (h : Represents p k B σ ψ u) (hne : ψ ≠ 0) :
    ∃ v ∈ B, u v ≠ 0 := by
  by_contra! hz
  apply hne
  ext x
  have hx := h x.toMul
  simp only [ofMul_toMul,fun i : B => hz i.val i.property,pow_zero,
    Finset.prod_const_one,map_one] at hx
  exact hx

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.represents
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.nonzero_mode
