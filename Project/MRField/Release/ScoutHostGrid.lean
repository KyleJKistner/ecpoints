import MRField.Release.ScoutHostPanel

/-!
# The quotient of two actual vertices supplies the two inertia signs

No condition on the other coordinates of the two vertices is needed.
The first digit on the absolute Galois group is the one obtained from
the original ratio by the character comparison in MRField.Arch.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8800
namespace MRScout.Orientation
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter Topology Function
open scoped Classical
open MRScout.Orient
open MRField.Auxiliary Local Place Finset IntermediateField MRField.Frobenius
open MRField.Ray MRField.Primes Prime.PIT
open MRField.Primes.Cells MRField.Sites MRField.Euler MRField.Symbols
open MRField.Sampling MRField.Sampling.Experiment MRField.Sampling.Experiment.Axes
open MRField.Sampling.Experiment.Axes.Panel
open ECPoints.Global ECPoints.Global.Cyclic ECPoints.Global.Procyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Multiplicative
variable {k : Type} [Field k] [NumberField k] {L : IntermediateField ℚ ℂ}
    [NumberField L] {h : Arch.number k ≤ L} {n : ℕ} [NeZero n] {s : Setup h n}
    {A : Type} {c : Atom (Arch.number k) n → A}
    {a b U ε : ℝ} {x i J : ℕ} {E : Character k → Prop}
    {l : ℕ} {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
    {P : e.Vector → Prop} {F : r.Panel P} {hn : 1 < n} {j : Fin l} {M : Menu L n}
    {m : ℕ} {C : ℝ} {p : ℕ} [Fact p.Prime]
local notation "K" => Arch.number k

variable {d : ℕ} {Γ : Type} {color : F.Vertex → Γ} (B : F.Rectangle d color)
    (new old : Fin l → Fin d)

def change : Hecke K := Arch.idele k (B.char new / B.char old)

theorem exponent : (change B new old)^n = 1 := by
  rw [change,B.change,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro u _
  rw [div_pow,F.exponent,F.exponent,div_one]

theorem sign_new (hneq : new j ≠ old j) :
    Ray.reading (B.site j (new j)) (change B new old) =
      Ray.reading (B.site j (new j)) (r.each (B.data j (new j))) ^ (1 : ℤ) := by
  rw [change,map_div,map_div,B.away old j (new j) hneq.symm,div_one,
    B.one_site,zpow_one]

theorem sign_old (hneq : new j ≠ old j) :
    Ray.reading (B.site j (old j)) (change B new old) =
      Ray.reading (B.site j (old j)) (r.each (B.data j (old j))) ^ (-1 : ℤ) := by
  rw [change,map_div,map_div,B.away new j (old j) hneq,one_div,
    B.one_site,zpow_neg_one]

theorem digit (hp : p ∣ n) :
    ∃ (a : GK K →* Multiplicative (ZMod p)) (la : LC₁ (𝓝) a),
      Match (galCharacter a la) ((change B new old)^(n/p)) ∧
      ∀ g : GK K, tateChar p (a g).toAdd =
        (B.char new / B.char old) ((Arch.group k).symm g) ^ (n/p) := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have hkill : ((change B new old)^(n/p))^p = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel hp,exponent]
  obtain ⟨a,la,ma⟩ := recover _ hkill
  have eq : galCharacter a la = (Arch.marks k (B.char new / B.char old)) ^ (n/p) := by
    apply GalChar.injective_hecke
    rw [(match_iff ..).mp ma,GalChar.hecke_pow]
    rfl
  refine ⟨a,la,ma,fun g => ?_⟩
  rw [← galCharacter_apply a la,eq,CFT.Char.pow_apply]
  rfl

end MRScout.Orientation
#print axioms MRScout.Orientation.exponent
#print axioms MRScout.Orientation.sign_new
#print axioms MRScout.Orientation.sign_old
#print axioms MRScout.Orientation.digit

