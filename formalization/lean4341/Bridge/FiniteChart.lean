import Selmer.WeilLocalConstant

/-!
# A one-precision input to the mixed local chart

At any one precision, exactness of the finite scalar cup for pairs
of integral classes having a Kummer reduction suffices for the mixed
chart, including its residue. The finite primitives need not lift to
integral ones or be compatible between different precisions.
-/
set_option autoImplicit false
noncomputable section
namespace ECPoints.Global.FiniteChart
open Selmer Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage ResidualRows
open Selmer.WeilLocal
open Module (Basis)

variable {R T G A : Type*} [CommRing R] [StarRing R] [AddCommGroup T] [Module R T]
  [Group G] [AddCommGroup A] {π : R} {L : G →* Module.End R T}
  {N : G → Filter G} {M : G →* AddMonoid.End A}
  {W : Tower π L N M} {f : Translation.Form R T} {χ : G →* R}
  {S : Type*} [CommRing S] {m : ℕ} {ρ : R →+* S}

def At (W : Tower π L N M) (f : Translation.Form R T) (χ : G →* R)
    (m : ℕ) (ρ : R →+* S) : Prop :=
  ∀ x y : Z π L N, Principal M (W.t m ∘ x.val) → Principal M (W.t m ∘ y.val) →
    ∃ b : G → S, LC₁ N b ∧ ∀ g h, ρ (χ g) * b h - b (g*h) + b g =
      ρ (cup11 f L x.val y.val g h)

variable {X Y E V I J : Type*} [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
  {L' : G →* Module.End E V} {f' : Translation.Form E V} {χ' : G →* E}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : Submodule R (H π L N)} {K : Lattice π L N} {F : Presentation P X Y}
  (h : At W f χ m ρ)
  (integral : ∀ z : Z π L N, (B π L N).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val))
  (U : F.Lift K) (Q : Coeff π L L') (ι : S →+* E)
  (pair : ∀ x y, ι (ρ (f.pair x y)) = f'.pair (Q.p x) (Q.p y))
  (char : ∀ g, ι (ρ (χ g)) = χ' g)
  [Fintype I] [Fintype J] (e : Basis I R X) (u : Basis J R Y)

include h integral pair char in
omit [Fintype J] in
theorem At.columns : Active.Exact N f' L' χ' (fun j => Q.p ∘ (U.b (u j)).val) := by
  have pr (y : Y) : Principal M (W.t m ∘ (U.b y).val) :=
    (integral _).mp (by rw [U.represents]; exact (F.gen y).property) m
  intro i j
  obtain ⟨b,hb,db⟩ := h (U.b (u i)) (U.b (u j)) (pr _) (pr _)
  refine ⟨ι ∘ b,fun g => (hb g).mono (fun _ hh => congrArg ι hh),?_⟩
  funext g t
  simpa only [s1,cup11,Function.comp_apply,map_sub,map_add,map_mul,char,pair,Q.act]
    using congrArg ι (db g t)

include h integral pair char in
theorem At.good : (Q.positive U e u).Good f' χ' := by
  refine Positive.short_good _ _ _ _ _ _ _ _ ?_
  let b := Pi.basisFun E J
  let v (j : J) := Q.p ∘ (U.b (u j)).val
  have eq : Active.mix v (fun y j => b.repr y j) = Q.b U u := by
    funext y g
    have hv := congrArg (Q.b U u) (b.sum_repr y)
    rw [map_sum] at hv
    simpa only [Active.mix,b,v,Finset.sum_apply,map_smul,Pi.smul_apply,
      Q.column₁] using congrFun hv g
  rw [← eq]
  exact (h.columns integral U Q ι pair char u).extend _


variable {k W₀ : Type*} [Field k] [StarRing k] [AddCommGroup W₀] [Module k W₀]
  {L₀ : G →* Module.End k W₀} (q : Level π 1 L L₀) (kill : q.ρ π = 0)
  {p : V →+ W₀} (square : ∀ t, p (Q.p t) = q.p t)
  {f₀ : Translation.Form k W₀} {χ₀ : G →* k}
  [Finite E] [Module.Free E V] [Module.Finite E V]
  (red : Chart.Transition p f' χ' f₀ χ₀ L' L₀) {n : ℕ} (nil : RingHom.ker red.ρ ^ n = ⊥)

def At.chart (min : F.Minimal) : Chart p (RingHom.ker red.ρ) f' χ' f₀ χ₀
    (Q.positive U e u) (U.positive q) := by
  have low := Q.residual U e u q kill square red.surj red.smul
  have good₀ : (U.positive q).Good f₀ χ₀ := by
    let q₀ := Coeff.ofLevel q (by rw [pow_one,kill])
    rw [← Coeff.ofLevel_positive U e u q (by rw [pow_one,kill])]
    refine h.good integral U q₀ (red.ρ.comp ι) ?_ ?_ e u
    · intro x y
      rw [RingHom.comp_apply,pair,red.pair,square,square]
      rfl
    · intro g
      rw [RingHom.comp_apply,char,red.char]
  exact Chart.truncated (Q.projective U min e u q kill square red.surj nil red.smul)
    (h.good integral U Q ι pair char e u) good₀ low.2 low.1 (U.compare q) rfl rfl rfl rfl

end ECPoints.Global.FiniteChart

#print axioms ECPoints.Global.FiniteChart.At.columns
#print axioms ECPoints.Global.FiniteChart.At.good
#print axioms ECPoints.Global.FiniteChart.At.chart
