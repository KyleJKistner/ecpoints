import Selmer.WeilLocalChart
import Selmer.ConstantPositive

/-!
# Constant extension of the Kummer chart

The mixed image of the integral columns agrees with the spans of the
baseline finite positive cochains. Consequently a fixed diagram can
use exactly its prescribed terms at a place with arbitrary reduction.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage ResidualRows

variable {R T G X Y E V I J S Z' : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [Group G] {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  [CommRing E] [AddCommGroup V] [Module E V] {L' : G →* Module.End E V}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : Submodule R (H π L N)} {K : Lattice π L N} {F : Presentation P X Y}
  (U : F.Lift K) (min : F.Minimal) [Fintype I] [Fintype J]
  (e : Basis I R X) (u : Basis J R Y)
  [CommRing S] [AddCommGroup Z'] [Module S Z'] {H' : G →* Module.End S Z'}
  {m : ℕ} (B₀ : Level π m L H') (kill₀ : B₀.ρ (π ^ m) = 0)
  (ι : S →+* E) (i : Z' →+ V)
  (smul : ∀ a v, i (a • v) = ι a • i v)
  (act : ∀ g v, i (H' g v) = L' g (i v))

namespace Coeff

def constant : Coeff π L L' where
  ρ := ι.comp B₀.ρ
  kill := ⟨m,by rw [RingHom.comp_apply,kill₀,map_zero]⟩
  p := i.comp B₀.p
  smul a x := by rw [AddMonoidHom.comp_apply,B₀.smul,smul]; rfl
  act g x := by rw [AddMonoidHom.comp_apply,B₀.act,act]; rfl

variable (Q : Coeff π L L') (square : ∀ t, Q.p t = i (B₀.p t))

theorem a_coordinates (x : X) :
    Q.a U e (MixedModel.coordinates Q.ρ e (Pi.basisFun E I) x) = Q.p (U.a x) := by
  induction e.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [MixedModel.coordinates_self,Q.column₀]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add,map_add,hy,hz,map_add,map_add]
  | smul r y _ hy => rw [MixedModel.coordinates_smul,map_smul,hy,map_smul,Q.smul]

include square in
theorem constant_zero : (Q.positive U e u).u0 =
    ConstantPositive.extend E i (U.positive B₀).u0 := by
  change LinearMap.range (Q.a U e) = _
  rw [← PositiveQuotient.span_columns (Pi.basisFun E I) (Q.a U e)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    dsimp only
    rw [Q.column₀,square]
    exact Submodule.subset_span ⟨⟨_,e j,rfl⟩,rfl⟩
  · rw [PositiveQuotient.span_columns]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨_,x,rfl⟩,rfl⟩
    exact ⟨_,(Q.a_coordinates U e x).trans (square _)⟩

include square in
theorem constant_one : (Q.positive U e u).u1 =
    ConstantPositive.extend E (i.compLeft G) (U.positive B₀).u1 := by
  change LinearMap.range (Q.b U u) = _
  rw [← PositiveQuotient.span_columns (Pi.basisFun E J) (Q.b U u)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    dsimp only
    rw [Q.column₁]
    exact Submodule.subset_span ⟨⟨_,u j,rfl⟩,funext fun g => (square ((U.b (u j)).val g)).symm⟩
  · rw [PositiveQuotient.span_columns]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨_,y,rfl⟩,rfl⟩
    exact ⟨_,(Q.coordinates U u y).trans (funext fun g => square ((U.b y).val g))⟩

private theorem extend_bot (E : Type*) [CommRing E] {A C : Type*}
    [AddCommGroup A] [Module S A] [AddCommGroup C] [Module E C]
    (i : A →+ C) : ConstantPositive.extend E i (⊥ : Submodule S A) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  dsimp only
  rw [(Submodule.mem_bot S).mp x.property,map_zero]
  exact Submodule.zero_mem _

include square in
theorem constant_positive (compat : (∀ g x, i (H' g x) = L' g (i x)) ∨
    U.positive B₀ = Positive.silent H' N) :
    Q.positive U e u = ConstantPositive.positive i (U.positive B₀) compat := by
  have h₀ := Q.constant_zero U e u B₀ i square
  have h₁ := Q.constant_one U e u B₀ i square
  simp only [positive,Positive.short,ConstantPositive.positive,Presentation.Lift.positive,
    extend_bot] at *
  congr 1

end Coeff

namespace Data
variable {k W₀ : Type*} [Field k] [AddCommGroup W₀] [Module k W₀]
  {L₀ : G →* Module.End k W₀} (q : Level π 1 L L₀) (kill : q.ρ π = 0)
  {p : V →+ W₀} (square : ∀ t, p (i (B₀.p t)) = q.p t)
  [StarRing R] [IsDomain R] [CharZero R] [WfDvdMonoid R]
  [StarRing E] [StarRing k] {A : Type*} [AddCommGroup A] {M : G →* AddMonoid.End A}
  {W : Tower π L N M} {f : Translation.Form R T} {χ : G →* R}
  {f' : Translation.Form E V} {χ' : G →* E} {f₀ : Translation.Form k W₀} {χ₀ : G →* k}
  [Finite E] [Module.Free E V] [Module.Finite E V] (s : Data W f χ)
  (integral : ∀ z : Z π L N, (B π L N).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val))
  (red : Chart.Transition p f' χ' f₀ χ₀ L' L₀) {n : ℕ}
  (nil : RingHom.ker red.ρ ^ n = ⊥)
  (scalar : ∀ r, red.ρ (ι (B₀.ρ r)) = q.ρ r)
  (pair : ∀ x y, ι (B₀.ρ (f.pair x y)) = f'.pair (i (B₀.p x)) (i (B₀.p y)))
  (char : ∀ g, ι (B₀.ρ (χ g)) = χ' g)

/-- Chart for the actual spans of the constant positive cochains. -/
def constantChart :
    Chart p (RingHom.ker red.ρ) f' χ' f₀ χ₀
      (ConstantPositive.positive i (U.positive B₀) (Or.inl act)) (U.positive q) := by
  let Q := Coeff.constant B₀ kill₀ ι i smul act
  rw [← Q.constant_positive U e u B₀ i (fun _ => rfl) (Or.inl act)]
  exact s.chart Q U min e u q kill square integral red nil scalar pair char

end Data
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.Coeff.constant
#print axioms Selmer.WeilLocal.Coeff.constant_positive
#print axioms Selmer.WeilLocal.Data.constantChart
