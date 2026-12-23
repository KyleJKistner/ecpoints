import MRField.Release.Selmer.MixedModelProjective
import MRField.Release.Selmer.SplittingJet
import MRField.Release.Selmer.RowsPlaces
import MRField.Release.Selmer.Surj
import MRField.Release.Selmer.ProjectiveTablesTrace

/-!
# Scalar trace and basis lifts over finite local coefficients

The involution fixes the residue field and the residue characteristic
is odd. The cochain trace supplies both pairing blocks. Only ordinary
residual classes are used to select the integral cochains.
-/
set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace Selmer.MixedModel
open ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
  ResidualSplitting Reduction

variable {E k : Type*} [CommRing E] [Field k]

theorem exists_half (ρ : E →+* k) (onto : Function.Surjective ρ) {n : ℕ}
    (nil : RingHom.ker ρ ^ n = ⊥) (odd : (2 : k) ≠ 0) : ∃ t : E, t + t = 1 := by
  obtain ⟨u,hu⟩ := onto ((2 : k)⁻¹)
  let f : E →ₗ[E] E := (2 * u) • LinearMap.id
  have e (x : E) : x - f x ∈ RingHom.ker ρ • (⊤ : Submodule E E) := by
    change x - (2 * u) * x ∈ RingHom.ker ρ * (⊤ : Ideal E)
    rw [Ideal.mul_top,RingHom.mem_ker,map_sub,map_mul,map_mul,map_ofNat,hu,
      mul_inv_cancel₀ odd,one_mul,sub_self]
  obtain ⟨x,hx⟩ := (lift_identity nil f e).2 1
  exact ⟨u * x,by rw [← two_mul,← mul_assoc]; exact hx⟩

variable {V W Γ S ι : Type*} [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : Γ →* E} {χ₀ : Γ →* k} {p : V →+ W}
  [Finite E]

/-- The trace on scalar cochains is integral. Duality, the local
dimension bounds, invariant vanishing and cohomological dimension
are statements over the residue field. No model, choice of basis,
or rank equality for the fibre is part of the data. -/
structure Data (red : Chart.Transition p f χ f₀ χ₀ L L₀)
    (charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G) where
  nil : ∃ n : ℕ, RingHom.ker red.ρ ^ n = ⊥
  odd : (2 : k) ≠ 0
  kernel : ∀ x, p x = 0 → x ∈ RingHom.ker red.ρ • (⊤ : Submodule E V)
  fix : ∀ r, red.ρ (star r) = red.ρ r
  sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y
  tr : A.Top E →ₗ[E] E
  kill : Descends A χ tr N O
  fixed : ∀ w, (∀ g, L₀ g w = w) → w = 0
  finite : ∀ v, FiniteDimensional k (HAt A L₀ O v)
  dims : ∀ v, Module.finrank k (HAt A L₀ O v) ≤ 2 * Module.finrank k (positiveAt G v)
  tateDual : ∀ a, Cycle A L₀ O a → (∀ z, Cycle A L₀ O z →
    tate A L₀ f₀ (reducedTrace A red.surj tr) a z = 0) → ∃ w, a = bd A L₀ w
  compact : CompactDuality A L₀ N O f₀ (reducedTrace A red.surj tr)
  globalDual : GlobalDuality A L₀ N O f₀ (reducedTrace A red.surj tr)
  topDual : ContinuousTail.TopDuality G
  cd : charts.residualTail.FieldCD

namespace Data

variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  (D : Data red charts)

abbrev cups := ((F.admissible f χ (fun v => (charts v).good)).evaluated
  D.kill D.sim F.stable).cups

def half : E := (exists_half red.ρ red.surj D.nil.choose_spec D.odd).choose

theorem half_spec : D.half + D.half = 1 :=
  (exists_half red.ρ red.surj D.nil.choose_spec D.odd).choose_spec

include D in
theorem ker (x : V) : p x = 0 ↔ x ∈ RingHom.ker red.ρ • (⊤ : Submodule E V) := by
  refine ⟨D.kernel x,fun hx => ?_⟩
  refine Submodule.smul_induction_on (p := fun y => p y = 0) hx ?_ ?_
  · intro a ha y _
    rw [red.smul,RingHom.mem_ker.mp ha,zero_smul]
  · intro y z hy hz
    rw [map_add,hy,hz,add_zero]

include D in
theorem sim₀ (g : Γ) (x y : W) :
    f₀.pair (L₀ g x) (L₀ g y) = χ₀ g * f₀.pair x y := by
  obtain ⟨a,rfl⟩ := red.onto x
  obtain ⟨b,rfl⟩ := red.onto y
  rw [← red.act,← red.act,← red.pair,← red.pair,D.sim,map_mul,red.char]

theorem kill₀ : Descends A χ₀ (reducedTrace A red.surj D.tr) N O :=
  reducedTrace_descends red.surj red.char D.kill

include D in
theorem fix_quot (r : E) :
    Ideal.Quotient.mk (RingHom.ker red.ρ) (star r) =
      Ideal.Quotient.mk (RingHom.ker red.ρ) r := by
  rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,D.fix,sub_self]

theorem left (y : F.Y) (x : F.X) :
    D.cups.P y x = D.tr (RawFibre.left A f L y.val x.val) := rfl

theorem sk (x : F.X) (y : F.Y)
    (hx : F.differential₁ x ∈ RingHom.ker red.ρ • (⊤ : Submodule E F.Y))
    (hy : charts.tail.g y = 0) :
    red.ρ (D.cups.Q x y) = -red.ρ (D.cups.P y x) := by
  have e := BarSymmetry.residual_skew
    ((F.admissible f χ (fun v => (charts v).good)).inputs D.kill D.sim
      (stable := F.stable) charts.tail.criterion)
    D.fix_quot hx hy
  rw [← map_neg,Ideal.Quotient.eq,RingHom.mem_ker,map_sub,sub_eq_zero,map_neg] at e
  exact e

theorem bd (y : F.Y) (hy : charts.tail.g y = 0) (w : F.B) :
    red.ρ (D.cups.P y (F.differential₀ w)) = 0 := by
  let H := F.admissible f χ (fun v => (charts v).good)
  have h : D.cups.P y (F.differential₀ w) = 0 :=
    BarSymmetry.boundary (C := charts.tail.C)
      (H.inputs D.kill D.sim (stable := F.stable) charts.tail.criterion)
      (H.bottomInputs D.kill D.sim (low := F.low)) y hy w
  rw [h,map_zero]

variable [Fintype ι] [DecidableEq ι]

include D in
/-- Represent the chosen global classes first by field-valued fibre
cycles and then by integral cochains. No integral cycle lift is needed. -/
theorem lift_basis (b : Basis ι k (GlobalSelmer G)) :
    ∃ h : (ι → E) →ₗ[E] F.X,
      (∀ a, G.differential₁ (columns F G (fun v => (charts v).low) h a) = 0) ∧
      ∀ i, ∃ z : selmerCycles G, z.val = p ∘ (h (Pi.single i 1)).val.1 ∧
        classOfGlobal G z = b i := by
  let low := fun v => (charts v).low
  let terms := diagram_terms F G red.onto D.kernel (fun v => (charts v).positive)
  choose z hz using fun i => (LinearMap.range (globalBoundary G)).mkQ_surjective (b i)
  choose y hy ey using fun i => lift_global G (z i)
  choose x hx using fun i => terms.lift (y i)
  let h := (Pi.basisFun E ι).constr E x
  have eval (i : ι) : h (Pi.single i 1) = x i := by
    rw [← Pi.basisFun_apply]
    exact Basis.constr_basis _ _ _ _
  have eq (i : ι) : columns F G low h (Pi.single i 1) = y i := by
    apply Subtype.ext
    rw [column_apply,eval]
    exact hx i
  refine ⟨h,?_,?_⟩
  · have e : G.differential₁.comp (columns F G low h) = 0 := by
      apply (Pi.basisFun k ι).ext
      intro i
      rw [Pi.basisFun_apply,LinearMap.comp_apply,eq,hy,LinearMap.zero_apply]
    exact fun a => LinearMap.congr_fun e a
  · intro i
    refine ⟨z i,?_,hz i⟩
    rw [eval,← ey]
    exact congrArg Prod.fst (hx i).symm

end Data
end Selmer.MixedModel

#print axioms Selmer.MixedModel.exists_half
#print axioms Selmer.MixedModel.Data.sk
#print axioms Selmer.MixedModel.Data.bd
#print axioms Selmer.MixedModel.Data.lift_basis
