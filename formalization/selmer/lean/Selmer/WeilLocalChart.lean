import Selmer.WeilLocalMixed
import Selmer.KummerControlRank

/-!
# Mixed charts, quotient comparisons and residual ranks

The same integral presentation and the same columns are used throughout.
Only the residue and specialized coefficients must be quotients of the
DVR. The source can be the full mixed-characteristic group ring.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage ResidualRows

variable {R T G X Y E V I J : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [Group G] {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  [CommRing E] [AddCommGroup V] [Module E V] {L' : G →* Module.End E V}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : Submodule R (H π L N)} {K : Lattice π L N} {F : Presentation P X Y}
  (Q : Coeff π L L') (U : F.Lift K) (min : F.Minimal) [Fintype I] [Fintype J]
  (e : Basis I R X) (u : Basis J R Y)
  {k W₀ : Type*} [Field k] [AddCommGroup W₀] [Module k W₀]
  {L₀ : G →* Module.End k W₀} (q : Level π 1 L L₀) (kill : q.ρ π = 0)
  {p : V →+ W₀} (square : ∀ t, p (Q.p t) = q.p t)

namespace Coeff

include min kill square in
theorem independent₀ :
    LinearIndependent k (fun i => p (Q.a U e (Pi.basisFun E I i))) := by
  simp only [Q.column₀,square]
  exact U.independent_zero min q (by rw [pow_one,kill]) e

include min kill square in
theorem independent₁ :
    LinearIndependent k (fun j g => p (Q.b U u (Pi.basisFun E J j) g)) := by
  simp only [Q.column₁,Function.comp_apply,square]
  exact U.independent_one min q (by rw [pow_one,kill]) u

section Reduction
variable {S W : Type*} [CommRing S] [AddCommGroup W] [Module S W]
  {L'' : G →* Module.End S W} (Q' : Coeff π L L'')
  {φ : E →+* S} (onto : Function.Surjective φ)
  (r : V →+ W) (smul : ∀ a v, r (a • v) = φ a • r v)
  (comm : ∀ t, r (Q.p t) = Q'.p t)

include onto smul comm in
theorem image₀ : ∀ y, y ∈ (Q'.positive U e u).u0 ↔ ∃ x ∈ (Q.positive U e u).u0, r x = y :=
  PositiveQuotient.image_of_columns onto r smul (Pi.basisFun E I) (Pi.basisFun S I)
    (Q.a U e) (Q'.a U e) (fun i => by rw [Q.column₀,Q'.column₀,comm])

include onto smul comm in
theorem image₁ : ∀ y, y ∈ (Q'.positive U e u).u1 ↔ ∃ x ∈ (Q.positive U e u).u1, r ∘ x = y :=
  PositiveQuotient.image_of_columns onto (r.compLeft G) (fun a v => funext fun g => smul a (v g))
    (Pi.basisFun E J) (Pi.basisFun S J) (Q.b U u) (Q'.b U u)
    (fun j => by
      rw [Q.column₁,Q'.column₁]
      exact funext fun g => comm ((U.b (u j)).val g))

end Reduction

variable {η : E →+* k} (res : Function.Surjective η) {n : ℕ}
  (nil : RingHom.ker η ^ n = ⊥) (ps : ∀ a v, p (a • v) = η a • p v)

include kill square res ps in
theorem residual : LowTerms p (Q.positive U e u) (U.positive q) ∧
    PositiveTerms p (RingHom.ker η) (Q.positive U e u) (U.positive q) := by
  let q₀ := ofLevel q (by rw [pow_one,kill])
  have eq : q₀.positive U e u = U.positive q := ofLevel_positive U e u q _
  have h₀ := Q.image₀ U e u q₀ res p ps square
  have h₁ := Q.image₁ U e u q₀ res p ps square
  rw [eq] at h₀ h₁
  refine ⟨⟨fun x => (h₀ x).mp,fun x hx => (h₀ _).mpr ⟨x,hx,rfl⟩,
    fun x hx => (h₁ _).mpr ⟨x,hx,rfl⟩⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (h₁ _).mp hx
    exact ⟨y,hy,fun _ => rfl⟩
  · intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (Submodule.mem_bot k).mpr (funext fun _ => funext fun _ => map_zero p)
  · intro z _
    rw [show z = 0 from Subtype.ext ((Submodule.mem_bot E).mp z.property)]
    exact Submodule.zero_mem _

variable [Finite E] [Module.Free E V] [Module.Finite E V]

include min kill square res nil ps in
theorem projective : (Q.positive U e u).Terms :=
  PositiveQuotient.short_projective res nil p ps (Pi.basisFun E I) (Pi.basisFun E J)
    (Q.a U e) (Q.b U u) (Q.δ F e u) (Q.lc U u) (Q.chain U e u) (Q.cycle U u)
    (Q.independent₀ U min e q kill square) (Q.independent₁ U min u q kill square)

include min kill square res nil ps in
theorem split : PositiveQuotient.SplitTerms (Q.positive U e u) :=
  PositiveQuotient.SplitTerms.short res nil p ps (Pi.basisFun E I) (Pi.basisFun E J)
    (Q.a U e) (Q.b U u) (Q.δ F e u) (Q.lc U u) (Q.chain U e u) (Q.cycle U u)
    (Q.independent₀ U min e q kill square) (Q.independent₁ U min u q kill square)

end Coeff

namespace Data
variable [StarRing R] [IsDomain R] [CharZero R] [WfDvdMonoid R]
  [StarRing E] [StarRing k] {A : Type*} [AddCommGroup A] {M : G →* AddMonoid.End A}
  {W : Tower π L N M} {f : Translation.Form R T} {χ : G →* R}
  {f' : Translation.Form E V} {χ' : G →* E}
  {f₀ : Translation.Form k W₀} {χ₀ : G →* k}
  [Finite E] [Module.Free E V] [Module.Finite E V]
  (s : Data W f χ)
  (integral : ∀ z : Z π L N, (B π L N).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val))
  (red : Chart.Transition p f' χ' f₀ χ₀ L' L₀) {n : ℕ}
  (nil : RingHom.ker red.ρ ^ n = ⊥)
  (scalar : ∀ r, red.ρ (Q.ρ r) = q.ρ r)
  (pair : ∀ x y, Q.ρ (f.pair x y) = f'.pair (Q.p x) (Q.p y))
  (char : ∀ g, Q.ρ (χ g) = χ' g)

/-- The mixed chart retains precisely the original reduction of the
integral Kummer group as its residual condition. -/
def chart : Chart p (RingHom.ker red.ρ) f' χ' f₀ χ₀ (Q.positive U e u) (U.positive q) := by
  have low := Q.residual U e u q kill square red.surj red.smul
  have good₀ : (U.positive q).Good f₀ χ₀ := by
    refine s.good integral U q (by rw [pow_one,kill]) ?_ ?_
    · intro x y
      rw [← scalar,pair,red.pair,square,square]
    · intro g
      rw [← scalar,char,red.char]
  exact Chart.truncated (Q.projective U min e u q kill square red.surj nil red.smul)
    (s.mixed_good integral U Q pair char e u) good₀ low.2 low.1 (U.compare q) rfl rfl rfl rfl

end Data
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.Coeff.independent₀
#print axioms Selmer.WeilLocal.Coeff.independent₁
#print axioms Selmer.WeilLocal.Coeff.residual
#print axioms Selmer.WeilLocal.Coeff.split
#print axioms Selmer.WeilLocal.Data.chart
