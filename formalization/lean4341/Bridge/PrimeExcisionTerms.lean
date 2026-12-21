import Bridge.PrimeExcisionSites

/-!
# Local scalar contributions under omission and inflation

Only equality on old local scalar two-cycles enters the comparison.
At new places the unramified intermediate group is used to eliminate
the extra terms.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical


section Trace
open ScalarRealization.Compact
variable {Γ G H S T W k : Type*} [Group Γ] [Group G] [Group H] [Field k]
  {X : Sites Γ S} {Y : Sites G T} {Z' : Sites H W}
  (f : Arrow X Y) (g : Arrow X Z')
  {N : Γ → Filter Γ} {L : ∀ v, X.D v → Filter (X.D v)}
  {M : G → Filter G} {P : ∀ v, Y.D v → Filter (Y.D v)}
  {A : H → Filter H} {B : ∀ v, Z'.D v → Filter (Z'.D v)}
  (hf : f.Continuous N L M P) (hg : g.Continuous N L A B)
  {ξ : Γ →* k} [Fintype T] [Fintype W]
  (u : Data Y (ξ.comp f.φ) M P) (v : Data Z' (ξ.comp g.φ) A B)
  (D : Type*) [CommRing D] [Algebra k D] [FiniteDimensional k D]

def TraceAgreement (N : Γ → Filter Γ) (L : ∀ v, X.D v → Filter (X.D v)) : Prop :=
  (∀ z ∈ Z X (twist D ξ) N L, u.trace D (f.top D z) = v.trace D (g.top D z)) ∧
  ∃ h : (Index4 X → D) →ₗ[D] D, ∀ z ∈ C X D N L,
    u.trace D (f.top D z) - v.trace D (g.top D z) = h (outgoing X (twist D ξ) z)

include hf hg in
theorem trace_agreement (van : Vanishing ξ N)
    (cont : ∀ s x, Tendsto (X.loc s) (L s x) (N (X.loc s x)))
    (same : f.EqualSum (O := L) g u v) :
    TraceAgreement f g u v D N L :=
  ⟨f.compare hf D g hg u v van cont same, f.compare_homotopy hf D g hg u v van cont same⟩
end Trace

attribute [local instance] Site.grp Site.top Site.cont Site.sep
variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {p : Nat.Primes} (hp : p ∈ s)
  [Fintype s] [Fintype t]
local notation "k" => ZMod p
local notation "χ₀" => character hp
local notation "B" => middle e M t
local notation "F" => O e s t
local notation "J" => retain M t
local notation "R" => arrow e M L i
local notation "A" => sites e L
local notation "j" => old i
local notation "r" => Retain.drop (retain M t) (middle e M t)
local notation "c" => Retain.continuous (retain M t) (middle e M t) (𝓝) (O e s t)
local notation "h" => arrow_cont e M L i
local notation "C" => scalar e M hp

variable (U : Data (sites e M) (character hp) (𝓝) (fun _ => 𝓝))
  (V : Data (sites e L) ((character hp).comp (project i)) (𝓝) (fun _ => 𝓝))

def Agree : Prop :=
  ∀ (v : s) (x : ScalarRealization.cycles ((χ₀).comp (loc e s v.val)) (𝓝))
    (y : ScalarRealization.cycles (((χ₀).comp (project i)).comp (loc e t (old i v).val)) (𝓝)),
    x.val = y.val → U.inv v x.val = V.inv (old i v) y.val

variable (agree : Agree e M L i hp U V)

include agree in
theorem term (v : s) (w : Arrow.Family (B) (χ₀) (F)) :
    (r).term (χ := (χ₀)) U w v = (R).term V w (old i v) := by
  let x := (r).localCycle (χ := (χ₀)) (c) v (w ((J).i v))
  let y := (R).localCycle (h) (old i v) (w ((R).j (old i v)))
  refine agree v x y ?_
  funext g g'
  change (w (Sum.inl v)).val g g' =
    (w (route e i (old i v)).place).val ((route e i (old i v)).localMap g)
      ((route e i (old i v)).localMap g')
  rw [route_retained e i]
  rfl

include agree in
theorem matchOld (v : s) (a : ∀ w, ((C) w).H2) :
    (r).contribution (χ := (χ₀)) (c) U v ((C) ((J).i v)) (a ((J).i v)) =
      (R).contribution (h) V (old i v) ((C) ((R).j (old i v))) (a ((R).j (old i v))) := by
  choose w hw using fun u => ((C) u).cls_surjective (a u)
  refine Eq.trans (congrArg ((r).contribution (χ := (χ₀)) (c) U v ((C) ((J).i v))) (hw _).symm) ?_
  refine Eq.trans ?_ (congrArg ((R).contribution (h) V (old i v) ((C) ((R).j (old i v)))) (hw _))
  exact ((r).contribution_cls (χ := (χ₀)) (c) U v _ w).trans
    ((term e M L i hp U V agree v w).trans ((R).contribution_cls (h) V (old i v) _ w).symm)

include agree in
theorem equal_sum : (r).EqualSum (χ := (χ₀)) (O := (F)) (R) U V :=
  (r).compare_procyclic (χ := (χ₀)) (R) (c) (h) U V (C) (old i) (matchOld e M L i hp U V agree)
    (fun u hu => added_pro e M _ (extra e M L i u hu))

variable (van : Compact.Vanishing (character hp) (𝓝))
  (D : Type*) [CommRing D] [Algebra (ZMod p) D] [FiniteDimensional (ZMod p) D]

include agree van in
theorem compare_of_agree :
    TraceAgreement (ξ := (χ₀)) (r) (R) U V D (𝓝) (F) :=
  trace_agreement (ξ := (χ₀)) (r) (R) (c) (h) U V D van
    (loc_cont e M) (equal_sum e M L i hp U V agree)

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.matchOld
#print axioms ECPoints.Global.Prime.Excision.equal_sum
#print axioms ECPoints.Global.Prime.Excision.compare_of_agree
