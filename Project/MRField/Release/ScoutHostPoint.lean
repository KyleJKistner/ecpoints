import MRField.Release.ScoutHostStamp

/-!
# A single arithmetic realization of the sampled row

The local group, the geometric lift, the exponent used by the sampler
and the original Hecke factor are fixed before the row function is chosen.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
namespace MRScout.Orientation
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter Topology Function
open scoped Classical
open MRScout.Orient
open MRField.Auxiliary Local Place Finset IntermediateField MRField.Frobenius
open MRField.Ray MRField.Primes Prime.PIT
open MRField.Primes.Cells MRField.Sites MRField.Euler MRField.Symbols
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {n : ℕ} [NeZero n] {r : Nat.Primes} {h : K ≤ L}
  {p : ℕ} [Fact p.Prime]
  {v : FinPlace K} {A : Type} {s : Setup h n} {c : Atom K n → A}
  {U X : ℝ} {i j : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}
  {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {ρ : GK L →* G}

structure Selection (s : Setup h n) (ρ : GK L →* G) (hd : n ∣ N)
    (p : ℕ) (v : FinPlace K) (ψ : Hecke K) (z : G)
    (ℓ : ℕ) [Fact ℓ.Prime] where
  point : qbar →+* Qpbar ℓ
  place : finPlace K point = v
  full : localGal L point = ⊤
  single : Single K p n point
  agree : single.factor = ψ
  τ : GK L
  power : (ZMod N)ˣ
  signed : Marking point single s.primitive (inc h) τ (ZMod.unitsMap hd power)
  lift : localGal K point
  geo : IsGeoFrob lift.val (resCard K point)
  above : upstairs K point full lift = τ
  rotated : ρ τ ^ power.val.val = z

variable (d : Shield s c t R U X i j) (hn : 1 < n) (hu : 0 < U)
    (hd : n ∣ N) (u : Trials L G N R U i j)

omit [Fintype G] [NeZero N] [Fact p.Prime] in
theorem select (hp : p ∣ n) (hx : u.2.2.1 ∈ ρ.range) :
    Nonempty (Selection s ρ hd p (d.take hn hu hd u).val.1
      (Auxiliary.factor s (d.take hn hu hd u).val) (traceOf ρ d.avoid u) u.1.val.val) := by
  obtain ⟨e,he,m⟩ := stamped d hn hu hd u hp
  have top : localGal L (Frobenius.choose u.2.1) = ⊤ :=
    local_top (d.avoid _ (mem_segment.mp u.1.prop).2.2) (by rw [Frobenius.chosen];exact u.2.1.prop)
  obtain ⟨κ,e',τ,full,g,v,hf,m',hg,a,q⟩ := m.point h top ρ hx
  refine ⟨⟨κ,v.trans (site d hn hu hd u),full,e',hf.trans he,τ,u.2.2.2,m',g,hg,a,?_⟩⟩
  rw [q]
  rfl

end MRScout.Orientation
#print axioms MRScout.Orientation.Selection
#print axioms MRScout.Orientation.select

