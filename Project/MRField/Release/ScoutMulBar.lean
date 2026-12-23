import MRField.Release.Bridge.ProcyclicHilbert
import MRField.Release.Bridge.LocalScalar

/-!
# Continuous scalar cochains in multiplicative notation

The convention agrees with Selmer.Bar. The terms on the two sides
of the local comparison may be cochains before taking the difference.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
namespace MRScout.MulBar
open Selmer.Primitive Function Filter Topology
variable {G U : Type} [Group G] [CommGroup U] (σ : G →* MulAut U)

def d (b : G → U) (g h : G) : U := σ g (b h) / b (g*h) * b g

def Cycle (z : G → G → U) : Prop := ∀ g h k, σ g (z h k) * z g (h*k) = z (g*h) k * z g h

theorem dd (b : G → U) : Cycle σ (d σ b) := by
  intro g h k
  simp only [d,map_mul,map_div,MulAut.mul_apply,mul_assoc]
  apply Additive.ofMul.injective
  have md (x y : U) : Additive.ofMul (x / y) = Additive.ofMul x - Additive.ofMul y := rfl
  have mm (x y : U) : Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y := rfl
  simp only [md,mm]
  abel

theorem d_div (a b : G → U) (g h : G) :
    d σ (fun i => a i / b i) g h = d σ a g h / d σ b g h := by
  simp only [d,map_div]
  rw [div_div_div_comm,div_mul_div_comm]

theorem d_mul (a b : G → U) (g h : G) :
    d σ (fun i => a i * b i) g h = d σ a g h * d σ b g h := by
  simp only [d,map_mul]
  rw [mul_div_mul_comm,mul_mul_mul_comm]

theorem d_pow (a : G → U) (n : ℕ) (g h : G) :
    d σ (fun i => a i ^ n) g h = d σ a g h ^ n := by
  simp only [d,map_pow,div_pow,mul_pow]

variable {σ}
theorem power {z : G → G → U} (hz : Cycle σ z) (n : ℕ) :
    Cycle σ (fun g h => z g h ^ n) := by
  intro g h k
  rw [map_pow,← mul_pow,hz, mul_pow]

theorem divide {x y : G → G → U} (hx : Cycle σ x) (hy : Cycle σ y) :
    Cycle σ (fun g h => x g h / y g h) := by
  intro g h k
  rw [map_div,div_mul_div_comm,hx,hy,div_mul_div_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_d (move : ∀ x : U, IsLocallyConstant (fun g => σ g x))
    {b : G → U} (hb : IsLocallyConstant b) : LC₂ (𝓝) (d σ b) := by
  apply (ECPoints.LocalCup.lc_iff _).mpr
  refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
  rintro ⟨g,h⟩
  filter_upwards [(continuous_fst.tendsto (g,h)).eventually (hb.eventually_eq g),
    (continuous_snd.tendsto (g,h)).eventually (hb.eventually_eq h),
    ((continuous_fst.mul continuous_snd).tendsto (g,h)).eventually (hb.eventually_eq (g*h)),
    (continuous_fst.tendsto (g,h)).eventually ((move (b h)).eventually_eq g)]
    with t a c e f
  change b t.1 = b g at a
  change b t.2 = b h at c
  change b (t.1*t.2) = b (g*h) at e
  change σ t.1 (b h) = σ g (b h) at f
  change d σ b t.1 t.2 = d σ b g h
  rw [d,d,c,e,a,f]

end MRScout.MulBar
#print axioms MRScout.MulBar.dd
#print axioms MRScout.MulBar.continuous_d
