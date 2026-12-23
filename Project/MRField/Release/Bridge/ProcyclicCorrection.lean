import MRField.Release.Bridge.ProcyclicSupport
import MRField.Release.Bridge.ProcyclicDescent

/-!
# The obstruction to descending a scalar primitive

An absolute primitive need not be a local one-cocycle. At each omitted
place subtract a local unramified primitive. The difference is a genuine
local cocycle, with the same inertial values as the normalized absolute
primitive. These values have finite support. The remaining arithmetic
input is a simultaneous global cocycle matching them on inertia.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

section Algebra
variable {G H k : Type} [Group G] [Group H] [CommRing k]

omit [Group G] in
theorem difference_lc [TopologicalSpace G] {b c : G → k}
    (hb : LC₁ (𝓝) b) (hc : LC₁ (𝓝) c) : LC₁ (𝓝) (b-c) :=
  fun g => ((hb g).and (hc g)).mono fun _ e => congrArg₂ (· - ·) e.1 e.2

theorem difference_s1 (ψ : G →* k) (a b : G → k) :
    s1 ψ (a-b) = s1 ψ a - s1 ψ b := by
  funext g h
  simp only [s1,Pi.sub_apply,mul_sub]
  abel

theorem restrict_s1 (ψ : G →* k) (r : H →* G) (b : G → k) :
    s1 (ψ.comp r) (b ∘ r) = fun g h => s1 ψ b (r g) (r h) := by
  funext g h
  simp only [s1,Function.comp_apply,MonoidHom.comp_apply,map_mul]

theorem identity_value {ψ : G →* k} {z : G → G → k} {b : H → k}
    {r : H →* G} (db : s1 (ψ.comp r) b = fun g h => z (r g) (r h)) :
    b 1 = z 1 1 := by
  simpa only [s1,map_one,one_mul,sub_self,zero_add] using congrFun (congrFun db 1) 1

end Algebra

variable {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [CommRing k]
  (S : Set (FinPlace K))

/-- The arithmetic approximation needed after local Kummer comparison.
The input a is a table of values, with no cocycle assertion on a. -/
def Correction (ψ : GK K →* k) : Prop :=
  ∀ a : GK K → k, {v : FinPlace K | ∃ i ∈ inertiaGroup v, a i ≠ 0}.Finite →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ), finPlace K ι ∉ S →
      ∃ b : localGal K ι → k, LC₁ (𝓝) b ∧ s1 (ψ.comp (resK K ι)) b = 0 ∧
        ∀ g : localGal K ι, g.val ∈ inertia ℓ → b g = a (resK K ι g)) →
    ∃ f : GK K → k, LC₁ (𝓝) f ∧ s1 ψ f = 0 ∧ ∀ v ∉ S, ∀ i ∈ inertiaGroup v, f i = a i

local notation "π" => QuotientGroup.mk' (ramKernel S)
variable {χ : GKS S →* k} {z : GKS S → GKS S → k} {b : GK K → k}

/-- Restrict the global primitive, then subtract a local unramified primitive.
The result is the actual one-cocycle to which Kummer theory applies. -/
theorem local_discrepancy [Finite k] (act : LC₁ (𝓝) χ) (lc : LC₂ (𝓝) z)
    (closed : Boundary.d₂ χ z = 0) (hb : LC₁ (𝓝) b)
    (db : s1 (χ.comp π) b = fun g h => z (π g) (π h))
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) (hv : finPlace K ι ∉ S) :
    ∃ u : localGal K ι → k, LC₁ (𝓝) u ∧ s1 ((χ.comp π).comp (resK K ι)) u = 0 ∧
      ∀ g : localGal K ι, g.val ∈ inertia ℓ → u g = b (resK K ι g) - b 1 := by
  obtain ⟨t,ht,dt,ti,_⟩ := scalar_primitive S ι act lc closed hv
  refine ⟨b ∘ resK K ι - t,
    difference_lc (fun g => (continuous_resK K ι).continuousAt (hb (resK K ι g))) ht,?_,?_⟩
  · rw [difference_s1,restrict_s1,db]
    exact sub_eq_zero.mpr dt.symm
  · intro g hg
    rw [Pi.sub_apply,Function.comp_apply,ti g hg,identity_value db]

/-- Primitive descent with the arithmetic input stated separately. The correction
is applied to the normalized primitive, even for non-normalized cochains. -/
theorem correct_and_descend [Finite k] (fix : Correction S (χ.comp π))
    (act : LC₁ (𝓝) χ) (lc : LC₂ (𝓝) z) (closed : Boundary.d₂ χ z = 0)
    (hb : LC₁ (𝓝) b) (db : s1 (χ.comp π) b = fun g h => z (π g) (π h)) :
    ∃ c : GKS S → k, LC₁ (𝓝) c ∧ s1 χ c = z := by
  let t : GKS S → k := fun _ => b 1
  let a : GK K → k := b - t ∘ π
  have ht : LC₁ (𝓝) t := fun _ => Filter.Eventually.of_forall fun _ => rfl
  have ha : LC₁ (𝓝) a := difference_lc hb (fun _ => Filter.Eventually.of_forall fun _ => rfl)
  have a1 : a 1 = 0 := sub_self _
  obtain ⟨f,hf,df,he⟩ := fix a (finite_inertial_support ha a1)
    (local_discrepancy S act lc closed hb db)
  have norm : (z - s1 χ t) 1 1 = 0 := by
    simp only [Pi.sub_apply,s1,t,map_one,one_mul,sub_self,zero_add,identity_value db]
  have dc : d₁ (χ.comp π) (a-f) = fun g h => (z - s1 χ t) (π g) (π h) := by
    change s1 (χ.comp π) ((b - t ∘ π) - f) = _
    rw [difference_s1,df,sub_zero,difference_s1,db,restrict_s1]
    rfl
  obtain ⟨c,hc,dd,_⟩ := scalar_descent_at_places S norm (difference_lc ha hf) dc
    (fun v hv i hi => sub_eq_zero.mpr (he v hv i hi).symm)
  refine ⟨c - (-t),difference_lc hc (fun _ => Filter.Eventually.of_forall fun _ => rfl),?_⟩
  change s1 χ c = z - s1 χ t at dd
  have hn : s1 χ (-t) = -s1 χ t := by
    funext g h
    simp only [s1,Pi.neg_apply,mul_neg]
    abel
  rw [difference_s1,dd,hn,sub_neg_eq_add,sub_add_cancel]


open Selmer.ScalarRealization in
/-- The arithmetic correction kills the entire kernel of inflation on
the archive's scalar H². No absolute injectivity input enters this step. -/
theorem inflation_injective {E : Type} [Field E] [Finite E] {ξ : GKS S →* E}
    (fix : Correction S (ξ.comp π)) (T : Conditions ξ (𝓝)) (U : Conditions (ξ.comp π) (𝓝)) :
    Injective (ScalarRealization.res π T U (fun _ => QuotientGroup.continuous_mk.continuousAt)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨w,rfl⟩ := T.cls_surjective x
  obtain ⟨lc,closed⟩ := mem_cycles.mp w.property
  obtain ⟨a,ha,da⟩ := (U.cls_zero (ScalarRealization.pull π
    (fun _ => QuotientGroup.continuous_mk.continuousAt) ξ w)).mp hx
  exact (T.cls_zero w).mpr (correct_and_descend S fix T.lc lc closed ha da)

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.local_discrepancy
#print axioms ECPoints.Global.Procyclic.correct_and_descend
#print axioms ECPoints.Global.Procyclic.inflation_injective
