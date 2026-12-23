import MRField.Release.QAProbeLevelSide
import MRField.Release.QAProbeTateLine
import MRField.Release.QACornerArithmetic

/-! A canonical old scalar on any prescribed residual coefficient table.
The cochains may be independently normalized before passing to the
working lattice. Only their first digits enter the query. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7600
namespace QAProbe.Native
open MRField MRField.Arch MRChecks.Layout MRChecks.Cochains MRChecks.Expansion
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open MRScout ECPoints.Global Finset Local
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p l : ℕ} [Fact p.Prime]
    {Λ : Type} (W : Plan p l Λ)
local notation "G₀" => GK (number k)
local instance QAProbeNativeTableAction : DistribMulAction (GK (number k)) (ZMod p) := tateAction (number k) p

abbrev Table (k : Type) [Field k] [NumberField k] :=
  GK (number k) → Finset (Fin l) → Value W

def product (a : Table W k) (g h : GK (number k)) : ZMod p :=
  MRChecks.Local.top (β W) W.J (fun I => (a g I).1)
    (fun I => (a (g*h) I).2 - (a g I).2)

def primitive (S : Set (FinPlace (number k))) (a : Table W k) : G₀ → ZMod p :=
  letI := Digit.scale ((tateLine (number k) p).comp (group k).toMonoidHom)
  fun g => QACorner.canonical S (fun x y => product W a (group k x) (group k y)) ((group k).symm g)

theorem primitive_eq {S : Set (FinPlace (number k))} {a b : Table W k}
    (he : ∀ g, ∀ I ⊆ W.J, a g I = b g I) : primitive W S a = primitive W S b := by
  have eq : product W a = product W b := by
    funext g h
    apply sum_congr rfl
    intro I hi
    simp only [he _ _ (mem_powerset.mp hi),he _ (W.J \ I) sdiff_subset]
  unfold primitive
  rw [eq]

variable {t : ℕ} {z : Fin l}
  (S : Set (FinPlace (number k))) (a : Table W k)
  (T : Twin (GK (number k)) (Coeff.pi p t) z W)

theorem product_eq (model : ∀ g, ∀ I ⊆ W.J, T.pair g I = a g I) :
    product W a = T.oldCup := by
  funext g h
  rw [product,Twin.oldCup,cup,T.product_eq,MRChecks.Local.top,MRChecks.Local.top]
  apply sum_congr rfl
  intro H hh
  have e : W.J \ H ⊆ W.J := sdiff_subset
  simp only [← model _ _ (mem_powerset.mp hh),← model _ _ e,Twin.pair,Side.read,Box.coord,
    ite_eq_left (mem_powerset.mp hh),ite_eq_left e,Side.cochain,MRChecks.Expansion.crossed T.Y.box g h,
    map_add,add_sub_cancel_left]

/-- A certificate for one old coefficient table. The group, coefficients
and scalar queried by the record do not depend on the certificate. -/
structure Box (t : ℕ) (z : Fin l) where
  twin : Twin (GK (number k)) (Coeff.pi p t) z W
  model : ∀ g, ∀ I ⊆ W.J, twin.pair g I = a g I
  lcX : IsLocallyConstant twin.X.cochain
  lcY : IsLocallyConstant twin.Y.cochain
  lcB : IsLocallyConstant (primitive W S a)
  outside : ∀ (q : Nat.Primes) (e : qbar →+* Qpbar q), finPlace (number k) e ∉ S →
    ∀ g ∈ inertiaAt (number k) e, twin.X.cochain g = 0 ∧ twin.Y.cochain g = 0 ∧
      primitive W S a g = 0
  solved : ∀ g h, d1 (primitive W S a) g h = product W a g h

variable {W S a} (B : Box W S a t z)

theorem Box.equation (g h : G₀) :
    d1 (primitive W S a) g h = B.twin.oldCup g h :=
  (B.solved g h).trans (congrFun (congrFun (product_eq W a B.twin B.model) g) h)

end QAProbe.Native
#print axioms QAProbe.Native.primitive_eq
#print axioms QAProbe.Native.product_eq
#print axioms QAProbe.Native.Box.equation
