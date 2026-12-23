import MRField.Release.QAInterpPrepared
import MRField.Release.QAInterpDigits

/-! Inertia readings on arbitrary favorable parts of an option matrix,
with a normalization chosen from a fixed, shorter palette. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d q : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (side : Bool)
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (c₀ : Trace A p t)
  (reserve : bad A p ⊆ s.S)
  (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
  (ok : NormalOptions F ht E)
  (lists : Bool → Fin d → SAV.GK k)
  (color : Paired A p t n l d)

def optionMark (i : Fin l) (a : Fin M) := (E i (Y i a)).τ (F.prime (Y i a))

abbrev panelShift :=
  let G := matrixGrid F j ht Y
  shifted G u v (actSign p t side) (actionOn A p t) (values A G u v side) c₀

local notation "G₀" => matrixGrid F j ht Y
local notation "X₀" => values A G₀ u v side
local notation "X" => panelShift F j ht side Y u v
local notation "τ" => optionMark F E Y
local notation "Z" => fun S => F.corner Y (vertex u v S)
local notation "γ" => actSign p t side (generator (p^(t+1)))

include reserve apart in
theorem omitted_site (S : Finset (Fin l)) (hit : F.favorable (Z S))
    (i : Fin l) (a : Fin M) (ha : vertex u v S i ≠ a) :
    X c₀ S (τ i a) = 0 := by
  let D := E i (Y i a)
  have good := panel_quiet A D F reserve
  have hl := panel_local D F j ht (Z S) side good Y apart u v S
  have hg := actual_good A G₀ u v side _ _ _ _ S ((F.favorable_iff _).mp hit).2 hl
  exact shifted_zero A G₀ u v side X₀ c₀ _ _ (hl.2.2 i a ha).1
    (hl.2.2 i a ha).2 (hg.2.2.2 i a ha)

include reserve ok in
theorem active_site (S : Finset (Fin l)) (i : Fin l) (a : Fin M)
    (ha : vertex u v S i = a) :
    X c₀ S (τ i a) = Coeff.pi p t • (X₀ S (τ i a) - digit γ • c₀) := by
  subst a
  let g := τ i (vertex u v S i)
  have good : Quiet A p g :=
    panel_quiet A _ F reserve _ (prime_out F (Y i (vertex u v S i)))
  have he : rot G₀ u v (actSign p t side) S g = γ :=
    congrArg (actSign p t side) (active_rotation F ht (Z S) i _ (ok i ((Z S) i)))
  change Coeff.pi p t • X₀ S g - weight G₀ u v (actSign p t side) S g •
    actionOn A p t g c₀ + c₀ = Coeff.pi p t • (X₀ S g - digit γ • c₀)
  rw [quiet_rep A g good,weight,he,← digit_eq,add_smul,one_smul,mul_smul,smul_sub]
  abel

theorem read_color (S : Finset (Fin l))
    (hc : optionPair F E n lists (Z S) = color) (i : Fin l) (a : Fin M)
    (ha : vertex u v S i = a) :
    Submodule.Quotient.mk (X₀ S (τ i a)) = (color side).1 i := by
  subst a
  exact congrFun (congrArg Prod.fst (congrFun hc side)) i

include reserve apart ok in
theorem same_reading (S T : Finset (Fin l))
    (hs : F.favorable (Z S)) (ht' : F.favorable (Z T))
    (hc : optionPair F E n lists (Z S) = optionPair F E n lists (Z T))
    (i : Fin l) (a : Fin M) (eq : vertex u v S i = vertex u v T i) :
    X c₀ S (τ i a) - X c₀ T (τ i a) ∈ multiples (Coeff.pi p t) (n+1) (Trace A p t) := by
  by_cases ha : vertex u v S i = a
  · have hb := eq.symm.trans ha
    have h := read_color F j ht side E Y u v lists _ S hc i a ha
    have h' := read_color F j ht side E Y u v lists
      (optionPair F E n lists (Z T)) T rfl i a hb
    obtain ⟨z,hz⟩ := (Submodule.Quotient.eq _).mp (h.trans h'.symm)
    have combine (x y w : Trace A p t) : Coeff.pi p t • (x - w) - Coeff.pi p t • (y - w) =
        Coeff.pi p t • (x - y) := by
      simp only [smul_sub]
      abel
    refine ⟨z,?_⟩
    rw [active_site F j ht side E Y u v c₀ reserve ok S i a ha,
      active_site F j ht side E Y u v c₀ reserve ok T i a hb,
      pow_succ' (Coeff.pi p t),mul_smul,← hz]
    exact combine _ _ _
  rw [omitted_site F j ht side E Y u v c₀ reserve apart S hs i a ha,
    omitted_site F j ht side E Y u v c₀ reserve apart T ht' i a (eq ▸ ha),sub_zero]
  exact Submodule.zero_mem _

include reserve apart ok in
theorem normalized_reading (hq : q ≤ n) (S : Finset (Fin l)) (hit : F.favorable (Z S))
    (hc : optionPair F E n lists (Z S) = color) (i : Fin l) (a : Fin M)
    (w : ShiftCode (Coeff.pi p t) q (Trace A p t)) (hw : code q color i = w) :
    X (shifts w side) S (τ i a) ∈ multiples (Coeff.pi p t) (q+1) (Trace A p t) := by
  subst w
  by_cases ha : vertex u v S i = a
  · have h := read_color F j ht side E Y u v lists color S hc i a ha
    obtain ⟨z,hz⟩ := code_good hq color i side _ h
    refine ⟨z,?_⟩
    rw [active_site F j ht side E Y u v _ reserve ok S i a ha,hz,
      pow_succ' (Coeff.pi p t),mul_smul]
  rw [omitted_site F j ht side E Y u v _ reserve apart S hit i a ha]
  exact Submodule.zero_mem _

end QAInterp
#print axioms QAInterp.omitted_site
#print axioms QAInterp.active_site
#print axioms QAInterp.read_color
#print axioms QAInterp.same_reading
#print axioms QAInterp.normalized_reading
