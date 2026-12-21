import Bridge.UnitDetection

/-!
# Trivial-coefficient degree-two local detection

The ground number field need only fix the p-th roots of unity. A support
which clears the ideal classes suffices for injectivity in degree two.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Detection
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative NumberField
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ}
  [Fact p.Prime] {s : Set Nat.Primes}
local notation "k" => ZMod p

variable (fix : ∀ g, tateLine K p g = 1) (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s)
local notation "S" => support K s
local notation "Γ" => GKS S
local notation "π" => QuotientGroup.mk' (ramKernel S)


include fix hp in
theorem injective_clears (odd : 2 < p) (clears : Idele.Clears K s) :
    InjectiveH₂ (Procyclic.places S) (1 : Γ →* k) := by
  have eq : Procyclic.quotientTate S p (away hp) = 1 := by
    apply MonoidHom.ext
    intro g
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel S) g
    exact fix g
  rw [← eq]
  exact Procyclic.injective_clears S odd (away hp) clears (fun _ h => h)

include fix hp in
theorem exact_of_local (odd : 2 < p) (clears : Idele.Clears K s)
    (z : Z2 (trivR k (GKS S)))
    (loc : ∀ v : S, ∃ b : localGal K (pointAt v.val) → k, IsLocallyConstant b ∧
      ∀ g h, b h - b (g*h) + b g =
        z.val (Procyclic.quotientLoc S (pointAt v.val) g)
          (Procyclic.quotientLoc S (pointAt v.val) h)) :
    ∃ b : Γ → k, IsLocallyConstant b ∧
      ∀ g h, b h - b (g*h) + b g = z.val g h := by
  have lc : LC₂ (𝓝) z.val := by
    intro g j
    have he := z.property.1.eventually_eq (g,j)
    rw [nhds_prod_eq] at he
    obtain ⟨U,hU,V,hV,a⟩ := mem_prod_iff.mp he
    exact ⟨U,hU,V,hV,fun r hr t ht => a (a := (r,t)) ⟨hr,ht⟩⟩
  have hd : Boundary.d₂ (1 : Γ →* k) z.val = 0 := by
    funext g j i
    simp only [Boundary.d₂,Pi.zero_apply,MonoidHom.one_apply,one_mul]
    rw [sub_add_eq_add_sub,sub_sub,sub_eq_zero]
    exact z.property.2 g j i
  obtain ⟨b,hb,db⟩ := injective_clears fix hp odd clears z.val lc hd (by
    intro v
    obtain ⟨a,ha,da⟩ := loc v
    have la := (IsLocallyConstant.iff_eventually_eq a).mp ha
    refine ⟨a,la,?_⟩
    funext g h
    simp only [d₁,MonoidHom.comp_apply,MonoidHom.one_apply,one_mul]
    exact da g h)
  refine ⟨b,(IsLocallyConstant.iff_eventually_eq _).mpr hb,fun g h => ?_⟩
  have e := congrFun (congrFun db g) h
  simpa only [d₁,MonoidHom.one_apply,one_mul] using e

end ECPoints.Global.Detection

#print axioms ECPoints.Global.Detection.exact_of_local
