import Bridge.PrimeMarkedCarry

/-!
# Pullback of the multiplicative calculation to a finite recording

The recording need not act faithfully. In particular adjoining an
unramified degree component makes no difference to this argument.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked.Brauer
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp



open Arith.LocalCoh
open Selmer.Reciprocity Selmer.Bar
variable {p q : Nat.Primes}
local notation "G" => GQp q
local notation "U" => (Qpbar q)ˣ
local notation "k" => ZMod p

variable {F H : Type} [Field F] [Group H] (e : Embeddings)
  (ι : F →+* Qpbar q) (L : H →* Monoid.End Fˣ)
  (r : GQp q →* H) (lc : IsLocallyConstant r)
  (ℓ : (GQp q → GQp q → ZMod p) →ₗ[ZMod p] ZMod p)
  (bd : ∀ b, IsLocallyConstant b → ℓ (s1 (Curve.localScalar p q) b) = 0)
  (odd : 2 < p.val)
  (hr : ℓ (fun g h => (reading p q).ψ g * (-kummer e p q h)) = 1)

def units {K : Type} [Field K] (ι : F →+* K) : Fˣ →* Kˣ :=
  Units.map ι.toMonoidHom

def pull (z : H → H → Fˣ) (g h : G) : U := units ι (z (r g) (r h))

def finiteValue (z : H → H → Fˣ) : k := value (e q) ℓ (pull ι r z)

variable (act : ∀ (g : GQp q) (x : Fˣ),
  units ι (L (r g) x) = action q g (units ι x))

include lc act bd in
theorem finite_classes (z : H → H → Fˣ) (b : H → Fˣ) :
    finiteValue e ι r ℓ (fun g h => z g h * coboundary L b g h) =
      finiteValue e ι r ℓ z := by
  let c := fun g => units ι (b (r g))
  have hc : IsLocallyConstant c := lc.comp (fun j => units ι (b j))
  have eq : pull ι r (fun g h => z g h * coboundary L b g h) =
      fun g h => pull ι r z g h * coboundary (action q) c g h := by
    funext g h
    simp only [pull,coboundary,c,map_div,map_mul,act]
  rw [finiteValue,eq,value_classes (e q) ℓ bd _ _ hc]
  rfl

include lc act bd odd hr in
theorem finite_norm (hpq : p.val ∣ q.val - 1) (a : Fˣ) (fixed : ∀ g, L g a = a)
    (n : H → ℕ) (add : ∀ g h, n (g*h) = (n g + n h) % p.val)
    (inert : ∀ g ∈ North.inertia q, n (r g) = 0) :
    finiteValue e ι r ℓ (fun g h => a ^ ((n g + n h) / p.val)) =
      (ord q (units ι a) : k) * n (r (North.frob q)) := by
  have hf (g : G) : action q g (units ι a) = units ι a := by rw [← act,fixed]
  have ha (g h : G) : (n ∘ r) (g*h) = (n (r g) + n (r h)) % p.val := by
    simp only [Function.comp_apply,map_mul,add]
  have hp : pull ι r (fun g h => a ^ ((n g + n h) / p.val)) =
      fun g h => (units ι a) ^ ((n (r g) + n (r h)) / p.val) := by
    funext g h
    exact map_pow (units ι) _ _
  rw [finiteValue,hp]
  exact carry hpq e ℓ bd odd hr _ hf _ (lc.comp n) ha inert

include bd in
theorem finite_compatible (zeta : k → Fˣ)
    (sign : ∀ a, units ι (zeta a) = μ p (e q) a) (z : H → H → k) :
    ℓ (fun g h => z (r g) (r h)) = finiteValue e ι r ℓ (fun g h => zeta (z g h)) := by
  have hp : pull ι r (fun g h => zeta (z g h)) =
      fun g h => μ p (e q) (z (r g) (r h)) := funext₂ fun g h => sign _
  rw [finiteValue,hp]
  exact (value_eq (e q) ℓ bd (represents p (e q) _)).symm

theorem uniform {hn : (q.val : F) ≠ 0} :
    ord q (units ι (Units.mk0 (q.val : F) hn)) = 1 :=
  ord_of_norm _ (by
    change ‖ι (q.val : F)‖ = _
    rw [map_natCast,zpow_one])

end ECPoints.Global.Prime.Excision.Marked.Brauer

#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.finite_classes
#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.finite_norm
#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.finite_compatible
