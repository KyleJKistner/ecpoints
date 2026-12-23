import OAI.NumberTheory.Transcendence.Arith.CentralLift.Absolute
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Transfer
import OAI.NumberTheory.Transcendence.Arith.Local.Place
import OAI.NumberTheory.Transcendence.Arith.CFT.Hasse
import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

/-!
# Detecting central extensions by finite places

Use the Hasse norm theorem and absolute central character extension
from openai/math. Local splittings suffice, without any global conductor
or compatibility bound on the local choices.

The closed-complement argument adapts the proof of Frame.bare from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI.NumberTheory.Transcendence.Arith.CentralLift.Frame (Apache 2.0).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4400

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CentralLift
open Topology Filter Subgroup

theorem hasse : CFT.HasseNorm :=
  CFT.HasseNorm.assemblyStep
    (@CFT.UpperNorm.assemblyStep (@Thesis.assemblyStepLTheory.{0}))

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem complement_near {A B H : Subgroup E}
    [Finite A] [A.Normal] (closed : IsClosed (B : Set E))
    (small : H ≤ A ⊔ B) (dis : Disjoint A B) :
    ∀ᶠ x in 𝓝 (1 : E), x ∈ H → x ∈ B := by
  have sep : ∀ᶠ x in 𝓝 (1 : E), ∀ a : A, (a:E)⁻¹*x ∈ B → (a:E) = 1 := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : (a:E) = 1
    · exact Eventually.of_forall fun _ _ => ha
    have hn : (a:E)⁻¹*1 ∉ B := by
      rw [mul_one,inv_mem_iff]
      exact fun h => ha (disjoint_def.mp dis a.property h)
    filter_upwards [(closed.preimage (continuous_id'.const_mul (a:E)⁻¹)).isOpen_compl.mem_nhds hn]
      with y hy h using (hy h).elim
  filter_upwards [sep] with x hx h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp (small h)
  rw [show a = 1 from hx ⟨a,ha⟩ (by simpa using hb),one_mul]
  exact hb

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  (P : E →* GQ)

def SplitsAt (K : IntermediateField ℚ ℂ) {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : qbar →+* Qpbar ℓ) : Prop :=
  ∃ t : localGal K ι →* E, Continuous t ∧ ∀ g, P (t g) = resQ ι g

variable {m : ℕ} [Finite P.ker]
omit [NumberField K] [CompactSpace E] [TotallyDisconnectedSpace E] in
theorem local_extends (pc : Continuous P) (ran : P.range = GK K)
    (cen : P.ker ≤ center E) (χ : P.ker →* rootsOfUnity m qbar)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) (s : SplitsAt P K ι) :
    IsClosed (decomp P ι : Set E) ∧ Extends P χ (decomp P ι) := by
  obtain ⟨t,ct,pt⟩ := s
  have small : decomp P ι ≤ P.ker ⊔ t.range := by
    rintro x ⟨g,hg⟩
    have hx : P x ∈ GK K := ran ▸ (show P x ∈ P.range from ⟨x,rfl⟩)
    let a : localGal K ι := ⟨g,show resQ ι g ∈ GK K from hg.symm ▸ hx⟩
    refine mem_sup_of_normal_left.mpr ⟨x/t a,?_,t a,⟨a,rfl⟩,div_mul_cancel ..⟩
    rw [MonoidHom.mem_ker,map_div,pt,div_eq_one]
    exact hg.symm
  have dis : Disjoint P.ker t.range := disjoint_def.mpr (by
    rintro _ hx ⟨g,rfl⟩
    have ge : g = 1 := Subtype.ext (resQ_injective ι (by
      rw [← pt,Subgroup.coe_one,map_one]
      exact hx))
    rw [ge,map_one])
  exact ⟨(isCompact_range (continuous_resQ ι)).isClosed.preimage pc,
    extends_of_complement χ cen dis small
      (complement_near (isCompact_range ct).isClosed small dis)⟩

theorem central_lift (pc : Continuous P) (ran : P.range = GK K)
    (cen : P.ker ≤ center E) (χ : P.ker →* rootsOfUnity m qbar)
    (hi : Complex.I ∈ K) (hm : ∀ z : ℂ, z^m = 1 → z ∈ K)
    (hp : m.Prime)
    (loc : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ), SplitsAt P K ι) :
    ∃ α : E →* rootsOfUnity m qbar, (∀ᶠ g in 𝓝 (1 : E), α g = 1) ∧
      ∀ k : P.ker, α k = χ k := by
  have fixed (z : rootsOfUnity m qbar) : Fixes P ⊤ z := by
    have hz := hm (z.val.val : ℂ)
      (show _ from congrArg Subtype.val (congrArg Units.val z.property))
    intro g _
    exact Units.ext ((mem_GK K).mp (ran ▸ (show P g ∈ P.range from ⟨g,rfl⟩)) _ hz)
  apply extend_char_primary χ pc cen hp ⟨1,(pow_one m).symm⟩ fixed
    (normLaw P pc ran hi hp hasse)
  rintro D ⟨ℓ,h,ι,rfl⟩
  exact local_extends P pc ran cen χ ι (loc ℓ ι)

end ECPoints.Global

#print axioms ECPoints.Global.hasse
#print axioms ECPoints.Global.central_lift
