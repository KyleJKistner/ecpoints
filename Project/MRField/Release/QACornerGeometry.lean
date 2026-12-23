import MRField.Release.QACornerGood
import MRField.Release.QACornerKummer
import MRField.Release.QACornerShift
import MRField.Release.QACornerIntegral
import MRField.Release.QACornerUnit
import MRField.Release.ScoutLatRestrict

/-!
# Arithmetic criteria for the local action on a changed lattice

A split torsion field of bounded depth suffices for the first digit.
On inertia the good reduction condition supplies every depth. The
scalar at an active generator then has a unit linear coefficient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3750000
set_option maxRecDepth 9100
namespace QACorner.Kummer
open MRField MRField.Orbit MRField.Arch MRScout MRScout.Selected MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {r : Nat.Primes} (i : qbar →+* Qpbar r.val)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {β : DiscreteAction (SAV.GK K) N}
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    (act : Carries s (Primary.action p (Change.model A φ hc)) β)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (q : Readings (Coeff.pi p t) V E) (full : q.Complete) (sep : q.Separates)
local notation "J" => number K
local notation "H" => localGal J i
local notation "τ" => localMap (k := K) i
local notation "α" => Change.model A φ hc
local notation "D" => Change.D A p t K
local notation "X" => AddCommGroup.primaryComponent (Change.fibre A p t K) p
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "op" => Primary.operator p D
local notation "L" => Primary.stable p (Ramified.stable ram)
local notation "B" => Carries.stable act L
local notation "π" => Coeff.pi p t
local notation "j" => AddSubgroup.subtype X
local notation "M" => A.Point (AlgebraicClosure K)
local notation "ζ" => Coeff.z p t

def splitAt (A : SAV.AbVar K) (p n : ℕ) (g : SAV.GK K) : Prop :=
  ∀ x : A.Point (AlgebraicClosure K), p^n • x = 0 → (pointAction A K).act g x = x

omit [Fact p.Prime] in
theorem sound_split (ok : Good.sound A p r) (g : H) (hg : g.val ∈ inertia r.val) (n : ℕ) :
    splitAt A p n (τ g) := by
  let := Ambient.baseAlgebra K
  obtain ⟨e,he⟩ := Ambient.exists_match i
  have h : τ g ∈ Ambient.inertiaRegion i K := ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact fun x k => (Ambient.global_good (Ambient.embedding K) e A ok.1 ok.2).torsion
    (Ambient.inertia_le_at e i K he h) x k

include hc in
theorem primary_onto : Function.Surjective op :=
  Primary.onto ram ((ram).surj
    (Orbit.divide (LastStep p t) p (SAV.PowAPI.surj A (AlgebraicClosure K) hp.out.pos)))

include act in
theorem residual_fixed (g : SAV.GK K) (fix : splitAt A p (1+l) g) (y : level E 1) :
    (level.action 1 B).act g y = y := by
  obtain ⟨x,ex,k⟩ := s.lift (primary_onto A φ hc) (show (E^1) y.val = 0 from y.property)
  obtain ⟨n,e⟩ := coordinates _ (φ g)⁻¹
  apply Subtype.ext
  change β.act g y.val = y.val
  have kt : E y.val = 0 := by
    simpa only [pow_one] using (show (E^1) y.val = 0 from y.property)
  have a := fixed_translation s act g e fix x ((ram).killed ((Primary.killed p).mp k))
  rw [ex] at a
  rw [a]
  clear a e
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',end_mul,ih]
    exact (congrArg (· + y.val) kt).trans (zero_add _)

theorem zeta_read (n b : ℕ) (x : V) :
    q.value b (ζ^n • x) = ((E+1)^n) (q.value b x) := by
  have eq (u : V) : q.value b (ζ • u) = (E+1) (q.value b u) := by
    have m := q.step b u
    change q.value b ((ζ - 1) • u) = E (q.value b u) at m
    rw [sub_smul,one_smul,map_sub] at m
    exact sub_eq_iff_eq_add.mp m
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih => rw [pow_succ' ζ,mul_smul,eq,ih,pow_succ' (E+1),end_mul]

theorem translation (g : H) (ok : Good.sound A p r) (hg : g.val ∈ inertia r.val)
    {n : ℕ} (e : generator (p^(t+1))^n = (φ (τ g))⁻¹) (x : V) :
    q.motion B full sep (τ g) x = ζ^n • x := by
  apply sep
  intro b
  rw [q.move,zeta_read]
  obtain ⟨z,ez⟩ := s.onto (q.value b x)
  obtain ⟨m,k⟩ := AddCommGroup.mem_primaryComponent.mp z.property
  rw [← ez]
  exact fixed_translation s act _ e (sound_split A i ok g hg m) z k

theorem generator_slope (g : H) (ok : Good.sound A p r) (hg : g.val ∈ inertia r.val)
    (ord : orderOf (φ (τ g)) = p^(t+1)) :
    ∃ d : (Coeff.O p t)ˣ, ∀ x, q.motion B full sep (τ g) x - x = π • ((d : Coeff.O p t) • x) := by
  obtain ⟨n,e⟩ := coordinates _ (φ (τ g))⁻¹
  obtain ⟨d,ed⟩ := rotation_unit ((orderOf_inv _).trans ord) e
  refine ⟨d,fun x => ?_⟩
  rw [translation A φ hc i s act q full sep g ok hg e,← mul_smul,← ed,sub_smul,one_smul]

end QACorner.Kummer
#print axioms QACorner.Kummer.sound_split
#print axioms QACorner.Kummer.primary_onto
#print axioms QACorner.Kummer.residual_fixed
#print axioms QACorner.Kummer.zeta_read
#print axioms QACorner.Kummer.translation
#print axioms QACorner.Kummer.generator_slope
