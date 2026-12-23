import MRField.Release.QACornerTrace

/-!
# From the output of §5 to PanelData

Side.of_output accepts the existential returned by panel_corner for
one sign. The upper action is evaluated even at the missing corner,
while the point tower is requested only on a proper face.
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
local notation "X" => QAInterp.shifted F u v sig (actionOn A p t) (values A F u v b)

def Proper (c : T) (raw : G → Finset (Fin l) → T) : Prop :=
  (∀ g, raw g D = 0) ∧
  (∀ g, ∀ I ⊂ D, eval π (raw g) I = X c I g) ∧
  ∀ g h, ∀ I ⊂ D,
    MRChecks.Action.factor π (a g) I (z::J.toList) • B ∅ g (eval π (raw h) I) -
      eval π (raw (g*h)) I + eval π (raw g) I ∈ multiples π (#J+2) T

structure Side where
  out : z ∉ J
  hit : ∀ I ⊂ insert z J, atLayer A p t (m+1) (F.χ (vertex u v I))
  shift : QAInterp.Trace A p t
  raw : SAV.GK K → Finset (Fin l) → QAInterp.Trace A p t
  valid : Proper A F u v b z J shift raw

def Side.of_output (out : z ∉ J) (hit : ∀ I ⊂ D, atLayer A p t (m+1) (F.χ (vertex u v I)))
    (c : T) (result : ∃ raw, Proper A F u v b z J c raw) : Side A F u v b z J :=
  ⟨out,hit,c,result.choose,result.choose_spec⟩

theorem action_at (out : z ∉ J) (I : Finset (Fin l)) (sub : I ⊆ D)
    (g : G) (n : ℕ) (x : T) :
    (q).value n (MRChecks.Action.factor π (a g) I (z::J.toList) • B ∅ g x) =
      (Change.model A (η I) (lc F u v b I)).act g ((q).value n x) := by
  have prod := QAInterp.action F u v sig ∅ I (by simp)
    (z::J.toList) (List.nodup_cons.mpr ⟨by simpa using out,J.nodup_toList⟩)
    (by simpa using sub) g
  rw [empty_union] at prod
  rw [← base_at A F u v b I g n x]
  simp only [QAInterp.base,LinearMap.smul_apply,← mul_smul,prod]

variable {A F u v b z J} (P : Side A F u v b z J)

def Side.facets : Facets π z J G T where
  out := P.out
  regular := regular_tate _ _ _
  «a» := a
  law := QAInterp.law F u v sig
  base := B ∅
  raw := P.raw
  missing := P.valid.1
  proper := P.valid.2.2

def Side.panel : PanelData A P.facets q where
  char := η
  lc := Grid.lc F u v b
  action := action_at A F u v b z J P.out
  proper I hi := by
    have eq : (fun g => eval π (P.facets.raw g) I) = X P.shift I :=
      funext fun g => P.valid.2.1 g I hi
    rw [eq]
    exact from_point A F u v b I (P.hit I hi) P.shift

end QACorner.Grid
#print axioms QACorner.Grid.Side.of_output
#print axioms QACorner.Grid.action_at
#print axioms QACorner.Grid.Side.facets
#print axioms QACorner.Grid.Side.panel
