import MRField.Release.QAInterpInterpolant

/-! Local conclusions for the same projected polynomial, with
the original proper-face hypotheses and no new cochain choices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool)
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (J' : Finset (Fin l))

variable {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (c₀ : Trace A p t) (T : Transport A p t V P) (h₀ : ℕ)

variable {F j ht ref side E Y u v J' c₀ T h₀}
local notation "box" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => panelShift F j ht side Y u v c₀
local notation "π" => Coeff.pi p t

namespace Interpolant
variable (I : Interpolant F j ht side Y u v J' c₀ T h₀)
    (L : LowerFaces F j ht ref E Y u v J' n d)
    (reserve : exceptions A p ⊆ s.S) (ok : NormalOptions F ht E)
    {e₀ d₀ n₀ : ℕ}
    (inside : ∀ z : V, Coeff.pi p t ^ e₀ • z ∈ LinearMap.range T.inc)
    (depth : recordingDepth l e₀ ≤ n) (scale : h₀ ≤ 2*e₀)

local notation "τ" => optionMark F E Y
local notation "C₀" => firstColor F j ht ref E Y u v n d

include L reserve ok inside depth scale in
theorem high (H : Finset (Fin l)) (hh : H ⊂ box) (i : Fin l) (a : Fin M)
    (ne : H.Nonempty) (other : H ≠ {i}) :
    I.raw (τ i a) H ∈ multiples π (l+3) P :=
  recorded_loss F j ht side E Y u v c₀ ((contains_bad A p).trans reserve)
    L.apart ok (panelLists F j ht ref d) C₀ ∅ H (L.colored H hh) i a (fun g => I.source g H)
    T.reg T.f T.inc T.inj inside scale depth (I.raw (τ i a) H)
    (I.scale _ _ (Finset.ssubset_iff_subset_ne.mp hh).1) ne other (I.coefficient H hh)

include L reserve ok inside depth scale in
theorem normalized (H : Finset (Fin l)) (hh : H ⊂ box) (i : Fin l) (a : Fin M)
    (shift : c₀ = shifts (code (shiftDepth e₀) C₀ i) side) :
    I.raw (τ i a) H ∈ multiples π 1 P := by
  subst c₀
  exact normalized_loss F j ht side E Y u v ((contains_bad A p).trans reserve)
    L.apart ok (panelLists F j ht ref d) C₀ ∅ H (L.colored H hh) i a (fun g => I.source g H)
    T.reg T.f T.inc T.inj inside scale depth (I.raw (τ i a) H)
    (I.scale _ _ (Finset.ssubset_iff_subset_ne.mp hh).1) _ rfl (I.coefficient H hh)

include L reserve ok inside in
theorem off_index (image : ∀ z : V, π^d₀ • z ∈ LinearMap.range T.f)
    (field : TrivialAt A (p^n₀) K) (enough : d₀ + (1+e₀) ≤ n₀)
    (H : Finset (Fin l)) (i : Fin l) (hi : i ∉ H) (hh : insert i H ⊂ box)
    (ne : u i ≠ v i) (a : Fin M) (ha : a = u i ∨ a = v i)
    (g : SAV.GK k) (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    I.raw g H ∈ multiples π 1 P := by
  have sub := Finset.ssubset_of_subset_of_ssubset (subset_insert i H) hh
  refine adjacent F j ht side E Y u v c₀ ∅ H ((contains_bad A p).trans reserve) ok
    T.f T.inc T.reg T.inj image inside field enough T.ambient T.act T.project T.stable
    L.apart i hi (notMem_empty i) ne ?_ ?_ (I.coefficient H sub)
    (fun g => I.raw g H) (fun g => I.scale g H (Finset.ssubset_iff_subset_ne.mp sub).1)
    (fun g => I.source g (insert i H)) (I.coefficient _ hh)
    (fun g => I.raw g (insert i H))
    (fun g => I.scale g _ (Finset.ssubset_iff_subset_ne.mp hh).1) a ha g hg
  · intro S hs
    rw [empty_union]
    exact L.hit S (Finset.ssubset_of_subset_of_ssubset hs hh)
  intro S hs
  rw [empty_union]
  exact L.same S (Finset.ssubset_of_subset_of_ssubset hs hh)

end Interpolant
end QAInterp
#print axioms QAInterp.Interpolant.high
#print axioms QAInterp.Interpolant.normalized
#print axioms QAInterp.Interpolant.off_index
