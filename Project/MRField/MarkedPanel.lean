import MRField.PointedChoice
import MRField.Enrich
import MRField.PrimeFamily

/-!
# A single auxiliary experiment for every finite collection of quotients

Only the smaller projections used to read one history need to satisfy a
size bound. The auxiliary group used to point a prime may be arbitrary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


open Frobenius Arrays

structure Menu (L : IntermediateField ℚ ℂ) (n : ℕ) where
  G : Type
  [group : Group G]
  [finite : Fintype G]
  q : GK L →* G
  N : ℕ
  [nz : NeZero N]
  divides : n ∣ N

attribute [instance] Menu.group Menu.finite Menu.nz

def Menu.joint {Z : Type} [Fintype Z] {Y : Z → Type}
    [∀ z, Group (Y z)] [∀ z, Fintype (Y z)] (f : ∀ z, GK L →* Y z)
    (d : Z → ℕ) [∀ z, NeZero (d z)] : Menu L n where
  G := Simultaneous f
  q := (MonoidHom.pi f).rangeRestrict
  N := commonPower n d
  divides := common_dvd n d

namespace Experiment.Axes.Panel
open Symbols Finset Local IntermediateField
variable {l : ℕ} {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
    {P : e.Vector → Prop} (F : r.Panel P) (hn : 1 < n) (j : Fin l) (M : Menu L n)

def excluded := exclude s.S (r.old F.rest) ∅

theorem shield : Shield s c (r.old F.rest) F.excluded U x i (r.which j) :=
  Shield.old s c (r.retained F.rest j) e.scale.lower e.scale.enough

abbrev Marked (hn : 1 < n) (j : Fin l) (M : Menu L n) :=
  (F.shield j).Copies hn (zero_lt_one.trans_le e.scale.lower)
    M.divides F.poles (F.outgoing j) M.G

def unmark (w : F.Marked hn j M) : F.OptionAt j :=
  (F.shield j).unwrap hn (zero_lt_one.trans_le e.scale.lower)
    M.divides F.poles (F.outgoing j) w

def cover [Fintype (F.OptionAt j)] : Cover (F.OptionAt j) where
  space := F.Marked hn j M
  down := F.unmark hn j M
  factor := letI := incAlg h
            mult (Arch.number k) L M.G M.N n
  balanced := by
    let _ := incAlg h
    let _ := @Fintype.ofFinite _ (e.availability (r.present j)).2
    have ht := (F.shield j).unwrap_mass (G := M.G) hn (zero_lt_one.trans_le e.scale.lower)
      M.divides F.poles (F.outgoing j)
    convert ht using 1
    rfl

end Experiment.Axes.Panel

namespace Series.Family
variable {T : Series s c E a b J ε} {l : ℕ} (D : T.Family l)
    (he : 0 < ε) (hn : 1 < n) (M : ℕ → Fin l → Menu L n)

def mark : (D.sequence he).Decoration :=
  fun d j =>
    letI : Fintype ((D.panels d).OptionAt j) := (D.sequence he).count d j
    (D.panels d).cover hn j (M d j)

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Family.mark
