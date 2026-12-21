import Bridge.PrimeFixedChart

/-!
# Constant positive diagrams over arbitrary finite coefficient algebras

At a fixed place the action intertwines constant sections. At a silent
place one can change the representation. A diagram with short residual
conditions then comes with a chart family without extra lift choices.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 4200

namespace ECPoints.Global.Prime.Excision.Constants
open Selmer Boundary ContinuousFibre Primitive ResidualRows
open Module Function PositiveQuotient ConstantPositive
open scoped Classical
variable {k R W V : Type*} [Field k] [CommRing R]
  [AddCommGroup W] [Module k W] [AddCommGroup V] [Module R V]
  {G : Type*} [Group G]
open Selmer.Bar

variable [StarRing R] [StarRing k]
  {S : Type*} {A : Sites G S} {N : G → Filter G} {O : ∀ v, A.D v → Filter (A.D v)}
  {χ : G →* R} {χ₀ : G →* k}
  {f : Translation.Form R V} {L : G →* Module.End R V}
  {f₀ : Translation.Form k W} {L₀ : G →* Module.End k W}

structure Short (Q : Diagram A L₀ N O) (f₀ : Translation.Form k W) (χ₀ : G →* k) : Prop where
  good : ∀ v, (Q.pos v).Good f₀ (χ₀.comp (A.loc v))
  compare : ∀ v, LocalComparison (Q.pos v)
  second : ∀ v, (Q.pos v).u2 = ⊥
  third : ∀ v, (Q.pos v).u3 = ⊥

variable (Q : Diagram A L₀ N O) (i : W →+ V)

def Fixed (L : G →* Module.End R V) : Prop :=
  ∀ v, (∀ g x, i (L₀ (A.loc v g) x) = L (A.loc v g) (i x)) ∨ Q.pos v = Positive.silent _ _

variable (hc : LC₁ N L) (fix : Fixed Q i L)

def diagram : Diagram A L N O where
  mul := Q.mul
  local_mul := Q.local_mul
  loc := Q.loc
  act := hc
  pos v := ConstantPositive.positive i (Q.pos v) (fix v)

omit [StarRing R] [StarRing k] in
theorem silent (v : S) (h : Q.pos v = Positive.silent _ _) :
    (diagram Q i hc fix).pos v = Positive.silent _ _ := by
  have zero : ∀ (P : Positive (L₀.comp (A.loc v)) (O v))
      (h : P = Positive.silent _ _),
      ConstantPositive.positive (H := L.comp (A.loc v)) i P (Or.inr h) =
        Positive.silent _ _ := by
    rintro _ rfl
    simp only [ConstantPositive.positive,Positive.silent,extend_bot]
  exact zero _ h

variable (ι : k →+* R) (sm : ∀ a x, i (a • x) = ι a • i x)
  (pair : ∀ x y, ι (f₀.pair x y) = f.pair (i x) (i y))
  (scal : ∀ g, ι (χ₀ g) = χ g)
  {p : V →+ W} (red : Chart.Transition p f χ f₀ χ₀ L L₀)
  (back : ∀ x, p (i x) = x)
  {n : ℕ} (nil : RingHom.ker red.ρ ^ n = ⊥)

def localize {G' : Type*} [Group G'] (r : G' →* G) :
    Chart.Transition p f (χ.comp r) f₀ (χ₀.comp r) (L.comp r) (L₀.comp r) where
  ρ := red.ρ
  surj := red.surj
  onto := red.onto
  smul := red.smul
  act g := red.act (r g)
  pair := red.pair
  char g := red.char (r g)

def family [Finite R] [Module.Free R V] [Module.Finite R V] (res : Short Q f₀ χ₀) :
    Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ (diagram Q i hc fix) Q :=
  fun v => chart ι i (Q.pos v) (fix v) sm pair (fun g => scal (A.loc v g))
    (localize red (A.loc v)) back nil (res.good v) (res.compare v) (res.second v) (res.third v)

section Map
variable {B U : Type*} [CommRing B] [AddCommGroup U] [Module B U]
  (φ : B →+* R) (a : U →+ V) (linear : ∀ b x, a (b • x) = φ b • a x)

include linear in
omit [StarRing R] in
theorem span_map {D : Set U} {C : Submodule R V} (gen : ∀ x ∈ D, a x ∈ C)
    (x : U) (hx : x ∈ Submodule.span B D) : a x ∈ C := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact gen x hx
  | zero => rw [map_zero]; exact C.zero_mem
  | add y z _ _ hy hz => rw [map_add]; exact C.add_mem hy hz
  | smul r y _ hy => rw [linear]; exact C.smul_mem _ hy

end Map

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.family
