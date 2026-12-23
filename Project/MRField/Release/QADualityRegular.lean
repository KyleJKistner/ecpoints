import MRField.Release.QADualityCoefficient
import MRField.Generator

/-!
# The rational trace kernel is one copy of the character field

The generator acts by translation in the argument. A cyclic vector is
the difference of two delta functions on the final subgroup. The scalar
action is linear, including at p = 2 and at the bottom layer.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 5100
namespace QADuality.Regular
open MRField Orbit Matrix
open scoped Classical
variable (p a : ℕ) [hp : Fact p.Prime]
local notation "C" => Indices p a
local notation "H" => LastStep p a
local notation "t" => generator (p^(a+1))
local notation "h₀" => (generator (p^(a+1)))^(p^a)
local notation "R" => ℚ_[p]
local notation "L" => Cyclo.L p a
local notation "ζ" => Cyclo.zeta p a

def space : Submodule ℚ_[p] (Indices p a → ℚ_[p]) where
  carrier := (integral (LastStep p a) ℚ_[p]).carrier
  zero_mem' := (integral _ _).zero_mem
  add_mem' := (integral _ _).add_mem
  smul_mem' c f hf := by
    intro i
    simp only [Orbit.trace,Pi.smul_apply,← Finset.smul_sum]
    exact (congrArg (c • ·) (Orbit.mem.mp hf i)).trans (smul_zero c)

local notation "W" => space p a

def rotate :
    Indices p a →* Module.End ℚ_[p] (space p a) where
  toFun u :=
    { toFun f := ⟨fun i => f.val (u*i),fun i => by
        simpa only [Orbit.trace,mul_left_comm u] using (Orbit.mem.mp f.prop) (u*i)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f =>
    Subtype.ext (funext fun i => congrArg f.val (one_mul i))
  map_mul' u v := LinearMap.ext fun f => Subtype.ext (funext fun i =>
    congrArg f.val (by rw [mul_comm u v,mul_assoc]))

theorem rotated (u : C) (f : W) (i : C) : (rotate p a u f).val i = f.val (u*i) := rfl

theorem polynomial :
    ∑ j ∈ Finset.range p, ((rotate p a t) ^ (p^a)) ^ j = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext i
  let ev : Module.End R W →+ R :=
    AddMonoidHom.mk' (fun B => (B f).val i) (fun _ _ => rfl)
  change ev (∑ j ∈ Finset.range p, ((rotate p a t) ^ (p^a)) ^ j) = 0
  have hf := (Orbit.mem.mp f.prop) i
  rw [trace_gen _ (last_group p a),order_last] at hf
  rw [map_sum]
  simp only [← map_pow]
  exact hf

def act : L →ₐ[R] Module.End R W :=
  Cyclo.act (p := p) (a := a) (B := Module.End R (↥W)) (rotate p a t) (polynomial p a)

theorem zeta_act : act p a ζ = rotate p a t :=
  Cyclo.act_zeta (p := p) (a := a) (B := Module.End R (↥W)) (rotate p a t) (polynomial p a)

def delta : (C → R) →ₗ[R] W where
  toFun f := ⟨fun i => f (h₀*i) - f i,Orbit.difference H f
    ⟨h₀,by rw [last_group];exact Subgroup.mem_zpowers _⟩⟩
  map_add' f g := Subtype.ext (funext fun i => show
    f (h₀*i) + g (h₀*i) - (f i + g i) = f (h₀*i) - f i + (g (h₀*i) - g i) by abel)
  map_smul' c f := Subtype.ext (funext fun i => (smul_sub c (f (h₀*i)) (f i)).symm)

def seed : W := delta p a (Pi.single 1 1)

theorem last_ne : h₀ ≠ 1 := by
  intro e
  have h := order_last p a
  rw [e,orderOf_one] at h
  exact hp.out.ne_one h.symm

theorem seed_ne : seed p a ≠ 0 := by
  intro he
  have e := congrArg (fun v : W => v.val 1) he
  change (Pi.single 1 1 : C → R) (h₀ * 1) - (Pi.single 1 1 : C → R) 1 = 0 at e
  simp [last_ne p a] at e

theorem delta_single (i : C) :
    delta p a (Pi.single i 1) = rotate p a i⁻¹ (seed p a) := by
  apply Subtype.ext
  funext j
  have hs (u : C) : (Pi.single i 1 : C → R) u = (Pi.single 1 1 : C → R) (i⁻¹*u) := by
    simp [Pi.single_apply,inv_mul_eq_one,eq_comm]
  change (Pi.single i 1 : C → R) (h₀*j) - (Pi.single i 1 : C → R) j =
    (Pi.single 1 1 : C → R) (h₀*(i⁻¹*j)) - (Pi.single 1 1 : C → R) (i⁻¹*j)
  rw [hs,hs,mul_left_comm i⁻¹]

end QADuality.Regular
#print axioms QADuality.Regular.act
#print axioms QADuality.Regular.seed_ne
#print axioms QADuality.Regular.delta_single
