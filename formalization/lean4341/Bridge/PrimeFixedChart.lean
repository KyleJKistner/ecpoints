import Bridge.PrimeFixedCups

/-!
# Constant positive charts from the residual columns

For a short residual condition, fixed local action and multiplier, a split
coefficient map and the residual comparison suffice. No auxiliary local
lattice or new choice of lifts is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 4200

namespace ECPoints.Global.Prime.Excision.Constants
open Selmer Boundary ContinuousFibre Primitive ResidualRows
open Module Function PositiveQuotient ConstantPositive
open scoped Classical
variable {k R W V : Type*} [Field k] [CommRing R]
  [AddCommGroup W] [Module k W] [AddCommGroup V] [Module R V]
  {G : Type*} [Group G]
open Selmer.Bar

variable [StarRing R] [StarRing k] [Finite R] [Module.Free R V] [Module.Finite R V]
  {N : G → Filter G} {χ : G →* R} {χ₀ : G →* k}
  {f : Translation.Form R V} {L : G →* Module.End R V}
  {f₀ : Translation.Form k W} {L₀ : G →* Module.End k W}
  (ι : k →+* R) (i : W →+ V)
  (Q : Positive L₀ N)
  (compat : (∀ g x, i (L₀ g x) = L g (i x)) ∨ Q = Positive.silent _ _)
  (sm : ∀ a x, i (a • x) = ι a • i x)
  (pair : ∀ x y, ι (f₀.pair x y) = f.pair (i x) (i y))
  (scal : ∀ g, ι (χ₀ g) = χ g)
  {p : V →+ W} (red : Chart.Transition p f χ f₀ χ₀ L L₀)
  (back : ∀ x, p (i x) = x)
  {n : ℕ} (nil : RingHom.ker red.ρ ^ n = ⊥)

def chart (good₀ : Q.Good f₀ χ₀) (compare : LocalComparison Q)
    (q₂ : Q.u2 = ⊥) (q₃ : Q.u3 = ⊥) :
    Chart p (RingHom.ker red.ρ) f χ f₀ χ₀ (ConstantPositive.positive i Q compat) Q := by
  have p₂ : (ConstantPositive.positive i Q compat).u2 = ⊥ := by
    change ConstantPositive.extend R _ Q.u2 = ⊥
    rw [q₂,extend_bot]
  have p₃ : (ConstantPositive.positive i Q compat).u3 = ⊥ := by
    change ConstantPositive.extend R _ Q.u3 = ⊥
    rw [q₃,extend_bot]
  have h₀ := ConstantPositive.image red.surj i p red.smul back Q.u0
  have h₁ := ConstantPositive.image red.surj (i.compLeft G) (p.compLeft G)
    (fun a x => funext fun g => red.smul a (x g))
    (fun x => funext fun g => back (x g)) Q.u1
  refine Chart.truncated ?_ (good ι i Q compat pair scal good₀ q₂) good₀ ?_ ?_ compare p₂ p₃ q₂ q₃
  · refine ⟨projective_zero ι i sm Q.u0 red.surj nil p red.smul back,
      projective_one ι i sm red.surj nil p red.smul back Q.u1 Q.lc1,?_,?_⟩
    · rw [p₂]; infer_instance
    · rw [p₃]; infer_instance
  · constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := (h₁ x).mp hx
      exact ⟨y,hy,fun _ => rfl⟩
    · intro z hz
      rw [p₂] at hz
      rw [(Submodule.mem_bot R).mp hz,q₂]
      exact (Submodule.mem_bot k).mpr (funext fun _ => funext fun _ => map_zero p)
    · intro z _
      have hh := (show (ConstantPositive.positive i Q compat).u2 ≤ ⊥ from p₂.le) z.property
      rw [show z = 0 from Subtype.ext ((Submodule.mem_bot R).mp hh)]
      exact Submodule.zero_mem _
  · exact ⟨fun x => (h₀ x).mp,fun x hx => (h₀ _).mpr ⟨x,hx,rfl⟩,
      fun x hx => (h₁ _).mpr ⟨x,hx,rfl⟩⟩

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.chart
