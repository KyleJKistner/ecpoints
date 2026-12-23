import MRField.Release.ScoutHostGrid

/-!
# A term on an actual panel probe

Only the sampled coordinate must ignore right inertia cosets. This
is automatic off the probe's excluded set and also follows by descent
from an unramified cochain at the selected place.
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

variable (w : F.Marked hn j M) (T : Panel.Probe F M m C) (S : Chosen w p)
    (f : T.D → ZMod p)
    {y : GK (Arch.number k) →* Multiplicative (ZMod p)} {ly : LC₁ (𝓝) y}
    {Z : GK (Arch.number k) → GK (Arch.number k) → qbarˣ}

def localCup (y : GK K →* Multiplicative (ZMod p)) :=
  fun g t : localGal K S.point =>
    (y (resK K S.point g)).toAdd *
      (tateLine K p (resK K S.point g) * f (T.proj (M.q (upstairs K S.point S.full t))))

def constant_on_inertia : Prop :=
  OnInertia ((T.proj.comp M.q).comp (upstairs K S.point S.full)) f

omit [Fact p.Prime] in
theorem outside (out : w.val.1.val ∉ T.R) : constant_on_inertia w T S f :=
  (smaller w T S).quiet f T.quiet out

omit [Fact p.Prime] in
theorem from_cochain (V : SAV.GK k → ZMod p)
    (desc : ∀ u : GK L, V ((Arch.group k).symm (Subgroup.inclusion (GK_antitone h) u)) =
      f (T.proj (M.q u)))
    (hu : ∀ g t : localGal K S.point, t.val ∈ Arith.Local.inertia w.val.1.val.val →
      V ((Arch.group k).symm (resK K S.point (g*t))) =
      V ((Arch.group k).symm (resK K S.point g))) :
    constant_on_inertia w T S f := by
  intro g t hi
  exact (desc (upstairs K S.point S.full (g*t))).symm.trans
    ((hu g t hi).trans (desc (upstairs K S.point S.full g)))

theorem probe_term {ψ : Hecke K} {sgn : ℤ}
    (ma : Match (galCharacter y ly) (ψ^(n/p)))
    (he : Ray.reading (F.prime (F.unmark hn j M w)) ψ =
      Ray.reading (F.prime (F.unmark hn j M w)) (r.each (F.unmark hn j M w)) ^ sgn)
    (unr : constant_on_inertia w T S f) (cyc : OnPowers f (T.read w).val)
    (cmp : UnitLocal.compares S.point Z (localCup w T S f y)) :
    AnyPlace.term S.point Z (sgn : ZMod p) (f (T.read w).val) :=
  (smaller w T S).term f T.constant ma he
    unr (test_powers w T S f cyc) cmp

variable {d : ℕ} {Γ : Type} {color : F.Vertex → Γ} (B : F.Rectangle d color)
    (new old : Fin l → Fin d)

theorem fresh (hneq : new j ≠ old j) (seen : F.unmark hn j M w = B.data j (new j))
    (ma : Match (galCharacter y ly) ((change B new old)^(n/p)))
    (unr : constant_on_inertia w T S f) (cyc : OnPowers f (T.read w).val)
    (cmp : UnitLocal.compares S.point Z (localCup w T S f y)) :
    AnyPlace.term S.point Z 1 (f (T.read w).val) := by
  have he : Ray.reading (F.prime (F.unmark hn j M w)) (change B new old) =
      Ray.reading (F.prime (F.unmark hn j M w)) (r.each (F.unmark hn j M w)) ^ (1 : ℤ) := by
    rw [seen]
    exact sign_new B new old hneq
  simpa only [Int.cast_one] using probe_term w T S f ma he unr cyc cmp

theorem original (hneq : new j ≠ old j) (seen : F.unmark hn j M w = B.data j (old j))
    (ma : Match (galCharacter y ly) ((change B new old)^(n/p)))
    (unr : constant_on_inertia w T S f) (cyc : OnPowers f (T.read w).val)
    (cmp : UnitLocal.compares S.point Z (localCup w T S f y)) :
    AnyPlace.term S.point Z (-1) (f (T.read w).val) := by
  have he : Ray.reading (F.prime (F.unmark hn j M w)) (change B new old) =
      Ray.reading (F.prime (F.unmark hn j M w)) (r.each (F.unmark hn j M w)) ^ (-1 : ℤ) := by
    rw [seen]
    exact sign_old B new old hneq
  simpa only [Int.cast_neg,Int.cast_one] using probe_term w T S f ma he unr cyc cmp

end MRScout.Orientation
#print axioms MRScout.Orientation.outside
#print axioms MRScout.Orientation.from_cochain
#print axioms MRScout.Orientation.probe_term
#print axioms MRScout.Orientation.fresh
#print axioms MRScout.Orientation.original

