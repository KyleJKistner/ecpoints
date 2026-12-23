import MRField.Release.QACornerGridEdges

/-! # Proper polynomials for characterwise point choices

The proper equations may be computed after choosing a constituent.
Only the finite-level boundary formula is needed for each of the
point cochains. No upper point, including one on the full trace,
is required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8700
namespace QACorner.Grid
open MRField MRField.Orbit Finset QAInterp
open MRChecks.Power MRChecks.Interpolation
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t m l M : ℕ} [hp : Fact p.Prime]
    (F : QAInterp.Grid K p m t l M) (u v : Fin l → Fin M)
    (b : Bool) (z : Fin l) (J : Finset (Fin l))
local notation "G" => SAV.GK K
local notation "π" => Coeff.pi p t
local notation "T" => QAInterp.Trace A p t
local notation "D" => insert z J
local notation "η" => atVertex F u v b
local notation "sig" => actSign p t b
local notation "B" => QAInterp.base F u v sig (actionOn A p t)
local notation "q" => trace A p t
local notation "a" => QAInterp.slope F u v sig

def Output (x : Finset (Fin l) → G → T) (c : T) (raw : G → Finset (Fin l) → T) : Prop :=
  (∀ g, raw g D = 0) ∧
  (∀ g, ∀ I ⊂ D, eval π (raw g) I = QAInterp.shifted F u v sig (actionOn A p t) x c I g) ∧
  ∀ g h, ∀ I ⊂ D,
    MRChecks.Action.factor π (a g) I (z::J.toList) • B ∅ g (eval π (raw h) I) -
      eval π (raw (g*h)) I + eval π (raw g) I ∈ multiples π (#J+2) T

def PointsAt (x : Finset (Fin l) → G → T) :=
  ∀ I ⊂ D, (q).FromPoint (Change.model A (η I) (lc F u v b I)) (x I)

structure Interpolant where
  out : z ∉ J
  x : Finset (Fin l) → SAV.GK K → QAInterp.Trace A p t
  shift : QAInterp.Trace A p t
  points : PointsAt A F u v b z J x
  raw : SAV.GK K → Finset (Fin l) → QAInterp.Trace A p t
  valid : Output A F u v b z J x shift raw

def Interpolant.of_output (out : z ∉ J) (x : Finset (Fin l) → G → T)
    (points : PointsAt A F u v b z J x) (c : T)
    (result : ∃ raw, Output A F u v b z J x c raw) :
    Interpolant A F u v b z J :=
  ⟨out,x,c,points,result.choose,result.choose_spec⟩

variable {A F u v b z J}

def Side.polynomial (P : Side A F u v b z J) : Interpolant A F u v b z J where
  out := P.out
  x := values A F u v b
  shift := P.shift
  points I hi := by
    let Z := (QAInterp.witness A b _ (P.hit I hi)).choose
    have hv : values A F u v b I = QAInterp.kummer A Z := by
      unfold values QAInterp.point
      rw [dite_eq_left (P.hit I hi)]
    rw [hv]
    exact fun n => ⟨Z.y n,fun g => rfl⟩
  raw := P.raw
  valid := P.valid

variable (P : Interpolant A F u v b z J)
local notation "X" => QAInterp.shifted F u v sig (actionOn A p t) (Interpolant.x P)
  (Interpolant.shift P)

def Interpolant.facets : Facets π z J G T where
  out := P.out
  regular := regular_tate _ _ _
  «a» := a
  law := QAInterp.law F u v sig
  base := B ∅
  raw := P.raw
  missing := P.valid.1
  proper := P.valid.2.2

theorem Interpolant.at_vertex (I : Finset (Fin l)) (hi : I ⊂ D) :
    (q).FromPoint (Change.model A (η I) (lc F u v b I)) (X I) := by
  intro n
  obtain ⟨y,hy⟩ := P.points I hi n
  refine ⟨Change.D A p t K y - (q).value n P.shift,fun g => ?_⟩
  rw [QAInterp.shifted,map_add,map_sub,Readings.step,hy,base_at,
    ← DiscreteAction.boundary_map _ (ramified p t (pointAction A K) (η I) (lc F u v b I)).stable]
  simp only [DiscreteAction.boundary,map_sub]
  abel

def Interpolant.panel : PanelData A P.facets q where
  char := η
  lc := Grid.lc F u v b
  action := action_at A F u v b z J P.out
  proper I hi := by
    rw [show (fun g => eval π (P.facets.raw g) I) = X I from funext fun g => P.valid.2.1 g I hi]
    exact P.at_vertex I hi

theorem Interpolant.edges : P.panel.Edges :=
  fun g i _ => edge_coordinate F u v b g i

end QACorner.Grid
#print axioms QACorner.Grid.Interpolant.of_output
#print axioms QACorner.Grid.Side.polynomial
#print axioms QACorner.Grid.Interpolant.at_vertex
#print axioms QACorner.Grid.Interpolant.panel
#print axioms QACorner.Grid.Interpolant.edges
