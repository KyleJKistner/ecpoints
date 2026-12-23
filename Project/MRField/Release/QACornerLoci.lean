import MRField.Release.ScoutReflect
import MRField.Release.QACornerProfile
import MRField.Release.QACornerRegion

/-!
# Comparisons at the retained primes

At fixed sites both tests use the upper character. At a moving
site the lower test uses the empty vertex. The direction that moves
is the only possible scalar in the old action.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9300
namespace QACorner.Sites
open Finset MRField MRField.Orbit MRField.Arch MRScout MRScout.Lattice
open MRScout.Tower MRScout.Reduction MRScout.Scalar
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CentralLift
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p a : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {z : ι} {I : Finset ι}
    (η : Finset ι → SAV.GK K →* Indices p a)
    (hc : IsLocallyConstant (η (insert z I))) (ht : IsLocallyConstant (η ∅))
local notation "G" => SAV.GK K
local notation "φ" => η (insert z I)
local notation "θ" => η ∅
local notation "inv" => Reflect.locally φ hc
local notation "opp" => Reflect.locally θ ht
local notation "π" => Coeff.pi p a
local notation "K₀" => number K
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {c l t : ℕ}
    {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P E c)
    (killed : ∀ x : level D 1, p • x = 0)
    {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
    {L₀ : α.stable D} {H : β.stable E}
    (left : Scale (Primary.operator p (Change.D A p a K)) D l)
    (right : Scale (Primary.operator p (Change.D A p a K)) E t)
    (carry₁ : Carries left (Primary.action p (Change.model A (η (insert z I)) hc)) α)
    (carry₂ : Carries right (Primary.action p (Change.model A (η (insert z I))⁻¹ (Reflect.locally (η (insert z I)) hc))) β)
    {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p a) V] [Module (Coeff.O p a) W]
    (q : Readings (Coeff.pi p a) V D) (u : Readings (Coeff.pi p a) W E)
    {C : Facets (Coeff.pi p a) z I (SAV.GK K) V}
    {C' : Facets (Coeff.pi p a) z I (SAV.GK K) W}
    (X : Projection C L₀) (Z : Projection C' H)
    (qx : q.Complete) (qy : u.Complete) (sx : q.Separates) (sy : u.Separates)
    (dx : Profile A η hc ht C left q)
    (dy : Profile A η⁻¹ (Reflect.locally (η (insert z I)) hc) (Reflect.locally (η ∅) ht) C' right u)
    {prime : Nat.Primes} (i : qbar →+* Qpbar prime.val)
local notation "P₁" => Kummer.working A φ hc left q
local notation "P₂" => Kummer.working A φ⁻¹ inv right u
local notation "P₀" => Kummer.working A θ ht left q
local notation "Q₀" => Kummer.working A θ⁻¹ opp right u
local notation "site" => point i
local notation "res" => localMap (k := K) i
local notation "dep" => (1+max l t)

structure Cups (v : Point) : Prop where
  high : X.High f Z v.2 (P₁ v) (P₂ v)
  top : X.Low f killed Z v.2 (P₁ v) (P₂ v)
  base : X.Low f killed Z v.2 (P₀ v) (Q₀ v)

local notation "cp" => Cups A η hc ht f killed left right q u X Z site

include dx dy in
theorem stationary (many : I.Nonempty) (same : ConstantAt z I η site) (cups : cp) :
    (X).Regular f killed Z i (P₁ site) (P₂ site) := by
  obtain ⟨hx,_,off⟩ := dx.fixed site many same
  obtain ⟨hy,calm,_⟩ := dy.fixed site many same.inverse
  exact .fixed hx hy calm off
    cups.top
    (cups.high)

include carry₁ carry₂ qx qy sx sy dx dy in
theorem varying (idx : ι) (hi : idx ∈ I) (move : Moving A z I η dep site idx)
    (cups : cp) : (X).Regular f killed Z i (P₁ site) (P₂ site) := by
  obtain ⟨chg,g,act⟩ := move
  have mem : idx ∈ insert z I := mem_insert_of_mem hi
  obtain ⟨hx,off⟩ := dx.varying site idx mem chg
  obtain ⟨hy,quiet⟩ := dy.varying site idx mem chg.inverse
  have ne : z ≠ idx := fun e => C.out (e.symm ▸ hi)
  have eq : insert idx (insert z (I.erase idx)) = insert z I := by
    rw [insert_comm,insert_erase hi]
  have out : idx ∉ insert z (I.erase idx) := by simp [ne.symm]
  have many : (insert z (I.erase idx)).Nonempty := insert_nonempty _ _
  have lx : 1+l ≤ dep := Nat.add_le_add_left (le_max_left _ _) _
  have ly : 1+t ≤ dep := Nat.add_le_add_left (le_max_right _ _) _
  have rx := Kummer.chart (r := prime) (a := g) (hc := hc) (ht := ht) (act := carry₁)
    (full := qx) (sep := sx) (s := left) (q := q) (i := i)
    hx eq out many (act.imp (fun h => h.lower lx) (fun h => h.lower lx))
  have ry := Kummer.chart (r := prime) (a := g) (hc := inv) (ht := opp) (act := carry₂)
    (full := qy) (sep := sy) (s := right) (q := u) (i := i)
    hy eq out many (act.imp (fun h => h.inverse.lower ly) (fun h => h.inverse.lower ly))
  exact .changing hi rx ry (fun a j hj hn => quiet a j (mem_insert_of_mem hj) hn)
    (fun a => off a z (mem_insert_self _ _) ne)
    (cups.base)
    (cups.high)

end QACorner.Sites
#print axioms QACorner.Sites.stationary
#print axioms QACorner.Sites.varying
