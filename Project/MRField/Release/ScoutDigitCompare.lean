import MRField.Release.ScoutDigitLocal
import MRField.Release.ScoutMarkPair

/-!
# The three local comparisons for a punctured box

Cancellation takes place in continuous cochains modulo unit boundaries.
For a test prime both residual products may be boundaries separately.
At a fixed prime even the upper pair may already be a boundary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6000
namespace MRScout.Site
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative ECPoints.Global.Procyclic
open MRScout.MulBar MRScout.UnitLocal Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable (K : IntermediateField ℚ ℂ) [NumberField K] {ℓ p : ℕ}
    [Fact ℓ.Prime] [Fact p.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "H" => localGal K ι
local notation "U" => (Qpbar ℓ)ˣ
local notation "π" => resK K ι
local notation "σ" => LocalCoh.Base.act (base K ι)
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "G" => GK K

omit [Fact p.Prime] in
theorem cancel (z : G → G → qbarˣ) (w : H → H → ZMod p)
    (e : compares ι z w) (hw : negligible K ι w) : trivialAt ι z := by
  obtain ⟨u,lu,hu⟩ := e
  obtain ⟨v,lv,hv⟩ := hw
  refine ⟨fun i => u i * v i,lu.mul lv,?_⟩
  intro g t
  rw [d_mul,hu,hv,div_mul_cancel]

omit [Fact p.Prime] in
theorem insert (z : G → G → qbarˣ) (w : H → H → ZMod p)
    (e : trivialAt ι z) (hw : negligible K ι w) : compares ι z w := by
  obtain ⟨u,lu,hu⟩ := e
  obtain ⟨v,lv,hv⟩ := hw
  refine ⟨fun i => u i / v i,lu.div lv,?_⟩
  intro g t
  rw [d_div,hu,hv]

end MRScout.Site

namespace MRScout.Digit
open MRField MRScout.Tower MRScout.Reduction MRScout.Scalar
open MRChecks.Cochains MRField.Arch ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift
open Function Filter Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {F : AddMonoid.End N}
  {r c p : ℕ} [Fact p.Prime]
local notation "U" => (AlgebraicClosure K)ˣ
local notation "G" => SAV.GK K
local notation "χ" => MonoidHom.comp (tateLine (number K) p) (MulEquiv.toMonoidHom (group K))
local notation "σ" => spin (F := K) (L := AlgebraicClosure K)
variable {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P F c)
  (h : ∀ x : level D r, p • x = 0)

  {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
  (L : α.stable D) (H : β.stable F) {n : ℕ}
  (δ : SAV.GK K → level D (r+n)) (y : SAV.GK K → level F (r+n))
  (b : SAV.GK K → SAV.GK K → ZMod p)
local notation "ρ" => level.action (r+n) H
open MRScout.UnitLocal MRScout.Site Arith.Local ECPoints.Global.Procyclic.Relative
variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "J" => number K
local notation "A" => localGal (number K) ι
local notation "π" => resK (number K) ι
local notation "γ" => MulEquiv.symm (group K)
local notation "τ" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (group K))) (resK (number K) ι)
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization
local notation "highCup" => Across.archive (upper f H δ y)
local notation "total" => Across.archive (corrected f H δ y b)

def Chart (X : A → A → ZMod p) : Prop :=
  ∃ (i j : ℕ) (a z : A → level D (r+n)) (q : A → level F (r+n)) (Y u : A → level F r),
    i+j=n ∧ (∀ g, δ (τ g) = a g + Scalar.shift D _ i (z g)) ∧
    (∀ t, y (τ t) = Scalar.shift F _ j (q t)) ∧
    (∀ t, level.reduce F r n (q t) = Y t + u t) ∧
    clears J ι (finiteTerm f H y ι a) ∧ negligible J ι (smallTerm f h H ι z u) ∧
    smallTerm f h H ι z Y = X

theorem chart (X : A → A → ZMod p) (hx : Chart f h H δ y ι X) :
    compares ι highCup X := by
  obtain ⟨i,j,a,z,q,Y,u,eq,hd,hy,hr,ha,hu,rfl⟩ := hx
  exact local_pair f h H δ y ι i j eq a z q Y u hd hy hr ha hu

theorem fixed_place (ht : trivialAt ι highCup)
    (hb : negligible J ι (fun g t => b (τ g) (τ t))) :
    AnyPlace.zeroAt (finPlace J ι) total := by
  apply AnyPlace.on_place _ (ι := ι) rfl
  apply (compare_zero (p := p) ι _).mp
  exact remove f H δ y b ι _ _ (fun _ _ => (sub_zero _).symm)
    (Site.insert J ι _ _ ht hb)

theorem ordinary (hx : Chart f h H δ y ι (fun g t => b (τ g) (τ t))) :
    AnyPlace.zeroAt (finPlace J ι) total := by
  apply AnyPlace.on_place _ (ι := ι) rfl
  apply (compare_zero (p := p) ι _).mp
  exact remove f H δ y b ι _ _ (fun _ _ => (sub_zero _).symm) (chart f h H δ y ι _ hx)

theorem exceptional {s v : ZMod p} (d : Mark.Data J p ι)
    (w : cycles ((tateLine J p).comp π) (𝓝)) (reading : Mark.Reads ι d w s v)
    (X X' : A → A → ZMod p) (e : ∀ g t, b (τ g) (τ t) = X' g t - w.val g t)
    (hx : Chart f h H δ y ι X)
    (hv : negligible J ι X) (hv' : negligible J ι X') : AnyPlace.term ι total s v :=
  ⟨d,w,remove f H δ y b ι X' w.val e
    (Site.insert J ι _ _ (Site.cancel J ι _ _ (chart f h H δ y ι X hx) hv) hv'), reading⟩

end MRScout.Digit
#print axioms MRScout.Digit.fixed_place
#print axioms MRScout.Digit.ordinary
#print axioms MRScout.Digit.exceptional

