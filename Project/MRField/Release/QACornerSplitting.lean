import MRField.Release.QACornerReserve
import MRField.Release.QACornerLocalChar
import MRField.Release.ScoutHostSingle
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

/-! # Splitting at all prolongations of every sampled option -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
namespace QACorner.Rows
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (Y : F.Matrix M) (u v : Fin l → Fin M)
  (z : Fin l) (I : Finset (Fin l)) (ht : t ≤ m)
local notation "D" => insert z I
local notation "B" => matrixGrid F z ht Y
local notation "η" => atVertex B u v false
local notation "G" => SAV.GK k
local notation "K₀" => Arch.number k
open MRField.Frobenius Prime.PIT IntermediateField
variable {n : ℕ} (ready : Ready A s n)

theorem option_group {a : Fin l} (y : F.OptionAt a) :
    decompGroup (F.prime y) ≤ GKrel K₀ K := by
  have : (GKrel K₀ K).Normal := s.gal
  obtain ⟨⟨w,hw,hd⟩,_⟩ :=
    (Auxiliary.kind_at (zero_lt_one.trans_le e.scale.lower) y.val.prop.1).2.2
  have he : w.resPrime = (F.prime y).resPrime := (FinPlace.resPrime_comap _ _).symm.trans
    (congrArg FinPlace.resPrime hw)
  have hl : w ∈ ones K (F.prime y).resPrime := mem_filter.mpr
    ⟨mem_pPlaces.mpr (congrArg Subtype.val he),hd⟩
  let W : ↥(ones K (F.prime y).resPrime) := ⟨w,hl⟩
  have place : finPlace K₀ (Frobenius.choose W) = F.prime y :=
    (MRScout.Orientation.at_prime h W).trans hw
  have full : localGal K (Frobenius.choose W) = ⊤ :=
    local_top (s.safe _ (F.outside y)) (by rw [Frobenius.chosen]; exact W.prop)
  have localBound : decompAt K₀ (Frobenius.choose W) ≤ GKrel K₀ K := by
    rintro _ ⟨g,rfl⟩
    exact (mem_localGal K _).mp (show g.val ∈ localGal K (Frobenius.choose W) by
      rw [full]; trivial)
  have bound := (decompGroup_le_normal (K := K₀) (Frobenius.choose W) _).mpr localBound
  rwa [place] at bound

include ready in
theorem option_good {a : Fin l} (y : F.OptionAt a) (q : Point)
    (atPlace : Point.place k q = F.prime y) : Good.sound A p q.1 := by
  have ok := ready.good (Point.place k q) (by rw [atPlace]; exact F.outside y)
  have eq : (Point.place k q).resPrime = q.1 := Subtype.ext (resPrime_finPlace K₀ q.2)
  exact eq ▸ ok.1

include ready in
theorem option_split {a : Fin l} (y : F.OptionAt a) (q : Point)
    (atPlace : Point.place k q = F.prime y) (g : Point.group k q) :
    Kummer.splitAt A p n (Point.map k q g) := by
  have : (GKrel K₀ K).Normal := s.gal
  have le : decompGroup (finPlace K₀ q.2) ≤ GKrel K₀ K :=
    (show decompGroup (Point.place k q) ≤ GKrel K₀ K by rw [atPlace]; exact option_group F y)
  exact ready.split ((decompGroup_le_normal (K := K₀) q.2 _).mp le
    (show resK K₀ q.2 g ∈ decompAt K₀ q.2 from ⟨g,rfl⟩))

end QACorner.Rows
#print axioms QACorner.Rows.option_group
#print axioms QACorner.Rows.option_good
#print axioms QACorner.Rows.option_split
