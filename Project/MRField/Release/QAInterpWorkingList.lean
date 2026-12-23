import MRField.Release.QAInterpWorkingTests

/-! Lists on the chosen stable lattice. The choice depends only on the
fixed local conditions and the fixed complementary inertia tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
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
  {P : QADuality.Piece A p t} (L : Working P)
namespace Working

abbrev parameter (φ : SAV.GK k →* Indices p t) (hc : IsLocallyConstant φ)
    (S : Set QACorner.Point) :=
  QACorner.LocalRule.parameter (L.action φ hc)
    (fun i : ↥S => (QACorner.Point.map k i.val : QACorner.Point.group k i.val → SAV.GK k))
    (fun i => L.localRule φ hc i.val) (L.commutes φ hc)

def Size (d : ℕ) : Prop :=
  ∃ (v : F.Vertex) (S : Set QACorner.Point),
    let μ := L.parameter (comparison F j ht side v) (comparison_lc F j ht side v) S
    Finite (level μ 1) ∧ Nat.card (level μ 1) ≤ 2^d

local notation "π" => Coeff.pi p t
local notation "C₀" => L.commonTests F j ht ref side
local notation "D₀" => tameMarks k
local notation "I₀" => awayTests D₀ F
local notation "ψ" => fixedTwist F j ht ref side

def list (d : ℕ) : Fin (l+d) → SAV.GK k :=
  if valid : ∃ f : Fin (l+d) → SAV.GK k, Detects π L.rep C₀ I₀ f then valid.choose
  else fun _ => 1

theorem list_valid (reserve : exceptions A p ⊆ s.S) (bound : L.Size F j ht side d) :
    Detects π L.rep C₀ I₀ (L.list F j ht ref side d) := by
  obtain ⟨v,S,fin,bd⟩ := bound
  let φ := comparison F j ht side v
  have lc := comparison_lc F j ht side v
  have ex : ∃ f : Fin (l+d) → SAV.GK k, Detects π L.rep C₀ I₀ f := by
    apply LatticeDigits.intrinsic_list L.digits (L.action φ lc) L.rep C₀ I₀
      (fun i : ↥S => (QACorner.Point.map k i.val : QACorner.Point.group k i.val → SAV.GK k))
      (fun i => L.localRule φ lc i.val) (L.commutes φ lc) (frobs D₀ F v)
      (L.first_action φ lc) (L.tests_sat (fixedRegion F) ψ)
      (fun x hx => L.tests_lc _ _ x hx 1) _ bd
    intro y hy hz hi hs
    exact ⟨hz,fun i => L.test_all F j ht ref side v D₀ reserve
      (reads_on _ F (panel_tame F)) hy hz hi hs i.val⟩
  rw [list,dite_eq_left ex]
  exact ex.choose_spec

theorem pool_le (D E : Marks k) (reserve : bad A p ⊆ s.S) (read : ReadsOn D F) :
    L.pool (fixedRegion F) ψ (awayTests D F) ≤ L.pool (fixedRegion F) ψ (awayTests E F) := by
  intro z hz
  obtain ⟨y,_,hy,cy,hy₀⟩ := L.lift_first (1 : SAV.GK k →* Indices p t)
    (IsLocallyConstant.const _) (fixedRegion F) ψ (awayTests D F) hz
  obtain ⟨v,⟨⟨hl,_⟩,eq⟩,rfl⟩ := Submodule.mem_map.mp hz
  refine Submodule.mem_map.mpr ⟨v,⟨⟨hl,?_⟩,eq⟩,rfl⟩
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun hg => ?_
  change v g ∈ multiples π 1 ↥L.space
  apply (LatticeDigits.zero_read L.digits _ _).mp
  have same := (LatticeDigits.same_read L.digits y v).mpr hy
  refine (congrFun same g).symm.trans ?_
  obtain ⟨w,hw,rfl⟩ := hg
  exact L.all_inertia cy (safe_out A fun h => hw (.inl (reserve h))) (read w hw)
    (hy₀ _ ⟨w,hw,rfl⟩) (E.emb w) (E.above w) _ (mark_mem E w)

theorem patched_list (E : ByOption F) (Y : F.Matrix M) (reserve : exceptions A p ⊆ s.S)
    (bound : L.Size F j ht side d) (ok : NormalOptions F ht E) :
    Detects π L.rep C₀ (awayTests (patch D₀ F E Y) F) (L.list F j ht ref side d) :=
  fun z hz => L.list_valid F j ht ref side reserve bound z
    (L.pool_le F j ht ref side _ _ ((contains_bad A p).trans reserve)
      (patch_reads D₀ F ht E Y (reads_on _ F (panel_tame F)) ok) hz)

end Working
end QAInterp
#print axioms QAInterp.Working.list_valid
#print axioms QAInterp.Working.pool_le
#print axioms QAInterp.Working.patched_list
