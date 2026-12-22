import Bridge.PowerReplacementRationalPair
import Bridge.PowerReplacementRationalPlane
import Bridge.ProcyclicSamplingZero
import Bridge.ProcyclicSamplingRadical

/-!
# Actual cocycle tuples with arbitrary abelian side data

On the cyclotomic kernel we may cut by the kernel of any further
abelian observation. The linear image may be any subgroup of SL₂.
Independent residual classes supply all translations over every such
linear value via the previously verified commutator argument.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs
open Filter
open scoped Topology Classical
open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Exclusion.PrimeIdeals
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n : ℕ) {B : Type} [CommGroup B] (ψ : (ECPoints.Curve.Record.level p n).ker →* B)
    {m : ℕ} (z : Fin m → Cycle E p)
local notation "W₀" => (Fin m → Leaf p)
local notation "L₀" => residual E p

def plane : ψ.ker →* Gamma.PlaneSL p :=
  (special E p n).comp ((toBase p n).toMonoidHom.comp ψ.ker.subtype)

local notation "f₀" => MonoidHom.rangeRestrict (plane E p n ψ)

theorem plane_same (a b : ψ.ker) :
    (f₀) a = (f₀) b ↔ (L₀) a.val.val = (L₀) b.val.val := by
  rw [Subtype.ext_iff]
  exact special_iff E p n (toBase p n a.val) (toBase p n b.val)

theorem plane_one (a : ψ.ker) :
    (f₀) a = 1 ↔ (L₀) a.val.val = 1 := by
  have e := plane_same E p n ψ a 1
  rw [map_one,Subgroup.coe_one,Subgroup.coe_one,map_one] at e
  exact e

theorem plane_size :
    Nat.card (plane E p n ψ).range ∣ p.val * (p.val^2 - 1) := by
  rw [←Gamma.order]
  exact Subgroup.card_subgroup_dvd_card _

theorem plane_width (g : ψ.ker) :
    width p ((L₀) g.val.val) = 1 ↔ (f₀) g ^ p.val = 1 ∧ (f₀) g ≠ 1 := by
  have e : (f₀) g ^ p.val = 1 ↔ plane E p n ψ g ^ p.val = 1 := Subtype.ext_iff
  have e' : (f₀) g ≠ 1 ↔ plane E p n ψ g ≠ 1 := not_congr Subtype.ext_iff
  rw [e,e']
  exact width_one_iff p (plane E p n ψ g)

@[instance_reducible] def move : MulAction ψ.ker (W₀) where
  smul a x i := (L₀) a.val.val (x i) - values E p z a.val.val i
  one_smul x := by
    funext i
    change (L₀) 1 (x i) - values E p z 1 i = x i
    rw [map_one,Module.End.one_apply,values_one,Pi.zero_apply,sub_zero]
  mul_smul a b x := by
    funext i
    change (L₀) (a.val.val*b.val.val) (x i) - values E p z (a.val.val*b.val.val) i =
      (L₀) a.val.val ((L₀) b.val.val (x i) - values E p z b.val.val i) - values E p z a.val.val i
    rw [map_mul,Module.End.mul_apply,values_mul,map_sub]
    abel

theorem fixed_iff (a : ψ.ker) :
    let _ := move E p n ψ z
    (∃ x : W₀, a • x = x) ↔ Vanish E p z a.val.val := by
  let _ := move E p n ψ z
  have e (x : W₀) : a • x = x ↔ ∀ i, (L₀) a.val.val (x i) - x i =
      values E p z a.val.val i := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    change (L₀) a.val.val (x i) - values E p z a.val.val i = x i ↔ _
    exact sub_eq_iff_eq_add'.trans sub_eq_iff_eq_add.symm
  constructor
  · rintro ⟨x,hx⟩ i
    exact ⟨x i,(e x).mp hx i⟩
  · intro h
    choose x hx using h
    exact ⟨x,(e x).mpr hx⟩

theorem transport (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z)) :
    let _ := move E p n ψ z
    ECPoints.Exclusion.PrimeIdeals.Affine.Transport (f₀) (W₀) := by
  let _ := move E p n ψ z
  change ECPoints.Exclusion.PrimeIdeals.Affine.Transport (f₀) (W₀)
  constructor
  · intro b x y
    obtain ⟨a,rfl⟩ := (plane E p n ψ).rangeRestrict_surjective b
    obtain ⟨g,he,hs,hv⟩ := fibre_values E p (ECPoints.Curve.Record.level p n) hp hi z hz ψ a.val
      (fun i => (L₀) a.val.val (x i) - y i)
    have hg : g ∈ ψ.ker := hs.trans (show ψ a.val = 1 from a.property)
    refine ⟨⟨g,hg⟩,(plane_same E p n ψ _ _).mpr he,?_⟩
    funext i
    change (L₀) g.val (x i) - values E p z g.val i = y i
    rw [he,hv]
    exact sub_sub_cancel _ _
  · intro a ha x hx y
    have h := (plane_one E p n ψ a).mp ha
    funext i
    have e := congrFun hx i
    change (L₀) a.val.val (x i) - values E p z a.val.val i = x i at e
    change (L₀) a.val.val (y i) - values E p z a.val.val i = y i
    rw [h,Module.End.one_apply,sub_eq_self] at e ⊢
    exact e

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.plane_same
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.plane_one
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.plane_size
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.plane_width
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.move
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.fixed_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.transport
