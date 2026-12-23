import MRField.Release.ScoutSelected
import MRField.Release.ScoutUnitPoint
import MRField.Release.ScoutTateLine

/-!
# Carry a global cup and its local primitives to the arithmetic complex

Unlike a comparison on classes, the identity here applies directly
to the cochains in the host's local condition.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace MRScout.Across
open MRField.Arch MRScout.PlaceMap MRScout.Selected
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CentralLift
open ECPoints.Global.Procyclic.Relative MRScout.MulBar MRScout.UnitLocal
open Function Filter Topology
variable {k K : Type} [Field k] [Field K] [NumberField K] [Algebra k K]
local notation "J" => number K
local notation "G" => SAV.GK K
local notation "U" => (AlgebraicClosure K)ˣ
local notation "γ" => MulEquiv.symm (group K)

variable (K) in
def send : U →* qbarˣ := Units.map (iso K).toRingEquiv.toRingHom.toMonoidHom

def archive (z : G → G → U) (i j : GK J) := send K (z (γ i) (γ j))

theorem equivariant (g : GK J) (x : U) :
    send K (spin (γ g) x) = spinK J g (send K x) :=
  Units.ext (down_spec K g x.val)

theorem root {n : ℕ} (x : ZMod n) : send K (Line.root K n x).toMul = rootChar n x :=
  Units.ext (Line.read_root K x)

theorem cycle {z : G → G → U} (hz : Cycle spin z) :
    Cycle (spinK J) (archive z) := by
  intro g h t
  simp only [archive,map_mul (γ),← equivariant,← map_mul (send K)]
  exact congrArg (send K) (hz _ _ _)

theorem lc {z : G → G → U} (hz : IsLocallyConstant (uncurry z)) :
    Selmer.Primitive.LC₂ (𝓝) (archive z) := by
  apply (ECPoints.LocalCup.lc_iff _).mpr
  have ht : Continuous (fun x : (GK J) × (GK J) => (γ x.1,γ x.2)) :=
    ((continuous_back K).comp continuous_fst).prodMk ((continuous_back K).comp continuous_snd)
  exact (hz.comp_continuous ht).comp (send K)

theorem kills {n : ℕ} {z : G → G → U} (hz : ∀ g h, z g h ^ n = 1)
    (g h : GK J) : archive z g h ^ n = 1 := by
  rw [archive,← map_pow,hz,map_one]

def test {E : Type} [Field E] [Algebra k E] (f : SAV.Lift k K E) (z : G → G → U) : Prop :=
  ∃ b : SAV.GK E → (AlgebraicClosure E)ˣ, IsLocallyConstant b ∧
    ∀ i j, b i * spin i (b j) / b (i*j) =
      Units.map f.top.toRingHom.toMonoidHom (z (f.res i) (f.res j))

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "H" => localGal J ι
local notation "E" => SAV.Place.Completion (place J ι)
local notation "τ" => PlaceMap.pull J ι

theorem atPlace (k : Type) [Field k] [Algebra k K] (z : G → G → U)
    (h : letI := scalars k K
         ∀ f : SAV.Lift k K J, test (((place J ι).lift k).comp f) z) :
    trivialAt ι (archive z) := by
  let := scalars k K
  obtain ⟨f,ht,hf⟩ := compatible k K ι
  let a := ((place J ι).lift k).comp f
  obtain ⟨b,lb,hb⟩ := h f
  let u := Units.map (PlaceMap.top J ι).toMonoidHom
  have mv (g : H) (x : (AlgebraicClosure E)ˣ) :
      (UnitLocal.base J ι).act g (u x) = u (spin (τ g) x) :=
    Units.ext ((pull_spec J ι g x.val).symm)
  have send_top (x : U) : u (Units.map a.top.toRingHom.toMonoidHom x) = emb ι (send K x) :=
    Units.ext (ht x.val)
  refine ⟨fun g => u (b (τ g)),(lb.comp_continuous (PlaceMap.continuous J ι)).comp u,?_⟩
  intro g i
  rw [d,mv,map_mul,div_mul_eq_mul_div,mul_comm,← map_mul,← map_div,hb,send_top,hf,hf]
  rfl

end MRScout.Across
#print axioms MRScout.Across.atPlace
#print axioms MRScout.Across.cycle
