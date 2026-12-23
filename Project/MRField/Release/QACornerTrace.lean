import MRField.Release.QAInterpActual
import MRField.Release.QACornerProper
import MRField.Release.QACornerLimit

/-! # The trace-zero tower of the §5 grid

Use its original cyclotomic action and chosen point towers, at every
precision. The choice of a point is used only at a favorable vertex.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
namespace QACorner.Grid
open MRField MRField.Orbit Finset QAInterp
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t m l M : ℕ} [hp : Fact p.Prime]
local notation "G" => SAV.GK K
local notation "π" => Coeff.pi p t
local notation "T" => QAInterp.Trace A p t
local notation "D" => Change.D A p t K

theorem limit (p t : ℕ) [hp : Fact p.Prime] :
    Limit (Coeff.pi p t) (Change.D A p t K) (QAInterp.tower p t (Geom A)) := by
  let φ : SAV.GK K →* Indices p t := 1
  have hc : IsLocallyConstant φ := IsLocallyConstant.const _
  exact ⟨QAInterp.pi_smul,fun _ => Iff.rfl,
    (ramified p t (pointAction A K) φ hc).surj
      (Orbit.divide (LastStep p t) p (SAV.PowAPI.surj A (AlgebraicClosure K) hp.out.pos))⟩

abbrev trace (p t : ℕ) [Fact p.Prime] := (limit A p t).readings

variable (F : QAInterp.Grid K p m t l M) (u v : Fin l → Fin M) (b : Bool)
local notation "η" => atVertex F u v b
local notation "sig" => actSign p t b
local notation "B" => QAInterp.base F u v sig (actionOn A p t)
local notation "q" => trace A p t

theorem lc (I : Finset (Fin l)) : IsLocallyConstant (η I) :=
  signed_lc b _ (F.order (vertex u v I))

theorem base_at (I : Finset (Fin l)) (g : G) (n : ℕ) (x : T) :
    (q).value n (B I g x) = (Change.model A (η I) (lc F u v b I)).act g ((q).value n x) := by
  change scalar p t (η I g)⁻¹ • untwisted (pointAction A K) p t g (x.val n) = _
  rw [scalar_smul]
  rfl

theorem from_point (I : Finset (Fin l)) (hit : atLayer A p t (m+1) (F.χ (vertex u v I)))
    (c : T) : (q).FromPoint (Change.model A (η I) (lc F u v b I))
      (QAInterp.shifted F u v sig (actionOn A p t) (values A F u v b) c I) := by
  let P := (QAInterp.witness A b _ hit).choose
  have hv : values A F u v b I = QAInterp.kummer A P := by
    unfold values QAInterp.point
    rw [dite_eq_left hit]
  exact (q).shifted (Change.model A (η I) (lc F u v b I))
    (ramified p t (pointAction A K) (η I) (lc F u v b I)).stable
    P (values A F u v b I) (fun n g => by rw [hv]; rfl) c
    (fun g => B I g) (fun n g => base_at A F u v b I g n c)

end QACorner.Grid
#print axioms QACorner.Grid.limit
#print axioms QACorner.Grid.base_at
#print axioms QACorner.Grid.from_point
