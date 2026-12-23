import MRField.Release.ScoutDigitSum
import MRField.Release.ScoutDigitSite

/-!
# One formula for all places, before applying a local invariant

Let a and y give the finite term, and z and u the residual error.
None of the three pieces is required to be a global cocycle on its own.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 6400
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

def upper (g t : G) : U := (pair f (r+n) (δ g) ((ρ).act g (y t))).toMul

omit [Fact p.Prime] in
theorem divide (g t : GK J) :
    Across.archive (corrected f H δ y b) g t =
      Across.archive (upper f H δ y) g t / rootChar p (b (γ g) (γ t)) := by
  rw [Across.archive,corrected,map_div,Across.root]
  rfl

theorem remove (X w : A → A → ZMod p)
    (e : ∀ g t, b (τ g) (τ t) = X g t - w g t)
    (hx : compares ι (Across.archive (upper f H δ y)) X) :
    compares ι (Across.archive (corrected f H δ y b)) w := by
  rw [show Across.archive (corrected f H δ y b) = _ from funext fun g => funext fun t =>
    divide f H δ y b g t]
  exact Site.strip J ι _ (fun g t => b (γ g) (γ t)) w X e hx

def finiteTerm (a : A → level D (r+n)) (g t : A) : qbarˣ :=
  Across.send K (pair f (r+n) (a g) ((ρ).act (τ g) (y (τ t)))).toMul

def smallTerm (z : A → level D (r+n)) (u : A → level F r) (g t : A) : ZMod p :=
  Residue.add f h (level.reduce D r n (z g)) ((level.action r H).act (τ g) (u t))

theorem local_pair (i j : ℕ) (e : i+j=n)
    (a z : A → level D (r+n)) (q : A → level F (r+n)) (Y u : A → level F r)
    (hd : ∀ g, δ (τ g) = a g + Scalar.shift D _ i (z g))
    (hy : ∀ t, y (τ t) = Scalar.shift F _ j (q t))
    (hr : ∀ t, level.reduce F r n (q t) = Y t + u t)
    (ha : clears J ι (finiteTerm f H y ι a))
    (hu : negligible J ι (smallTerm f h H ι z u)) :
    compares ι (Across.archive (upper f H δ y)) (smallTerm f h H ι z Y) := by
  apply combine J ι _ _ _ _ ha hu
  intro g t
  let := action (level.action (r+n) H)
  let := action (level.action r H)
  have e₁ : pair f (r+n) (δ (τ g)) (τ g • y (τ t)) =
      pair f (r+n) (a g) (τ g • y (τ t)) +
      Line.root K p (smallTerm f h H ι z u g t) + Line.root K p (smallTerm f h H ι z Y g t) := by
    rw [hd,map_add,AddMonoidHom.add_apply,hy,← shift_act H (r+n) j,Residue.last f h n i j e,
      reduce_act H r n,hr,smul_add]
    change _ + Line.root K p (Residue.add f h _ (_ + _)) = _
    rw [map_add,map_add,add_comm (Line.root K p _),← add_assoc]
    rfl
  change Across.send K (pair f (r+n) (δ (τ g)) (τ g • y (τ t))).toMul = _
  have tm (u v : Additive U) : (u+v).toMul = u.toMul * v.toMul := rfl
  rw [e₁,tm,tm,map_mul,map_mul,Across.root,Across.root]
  rfl

end MRScout.Digit
#print axioms MRScout.Digit.remove
#print axioms MRScout.Digit.local_pair

