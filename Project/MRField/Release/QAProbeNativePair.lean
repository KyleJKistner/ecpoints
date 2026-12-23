import MRField.Release.QAProbeNativeTable

/-! Exact identification of the §6 scalar, continuity, and inertia.
The only comparison with the layout is on the two first digits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
namespace QAProbe.Native
open MRField MRField.Arch MRChecks.Layout MRChecks.Cochains
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open MRScout MRScout.Tower MRScout.Scalar MRScout.Reduction
open ECPoints.Global Finset Local QACorner
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p t l : ℕ} [Fact p.Prime]
    {Λ : Type} {W : Plan p l Λ} {z : Fin l}
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {δ : AddMonoid.End M} {δ' : AddMonoid.End N} {d : ℕ}
    {tower : Family δ (Additive (AlgebraicClosure k)ˣ)} (f : Cover tower δ' d)
    (kill : ∀ x : level δ 1, p • x = 0)
    {ρ : DiscreteAction (SAV.GK k) M} {σ : DiscreteAction (SAV.GK k) N}
    {L : ρ.stable δ} {H : σ.stable δ'}
    {U V : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup V] [Module (Coeff.O p t) V]
    {F : Facets (Coeff.pi p t) z W.J (SAV.GK k) U}
    {F' : Facets (Coeff.pi p t) z W.J (SAV.GK k) V}
    (X : QACorner.Projection F L) (Y : QACorner.Projection F' H)
    (ξ : level δ 1 ≃+ W.V) (η : level δ' 1 ≃+ W.W)
    (S : Set (FinPlace (number k))) (a : Table W k)

local notation "G₀" => GK (number k)
local instance QAProbeNativePairAction : DistribMulAction (GK (number k)) (ZMod p) := tateAction (number k) p

structure Matches : Prop where
  pairing : ∀ x y, Residue.add f kill x y = MRChecks.Layout.β W (ξ x) (η y)
  coeff : ∀ g, ∀ I ⊆ W.J,
    (ξ (X.table g I), η (Y.table g I)) = a (group k g) I

variable {f kill X Y ξ η S a} (h : Matches f kill X Y ξ η a)
include h

theorem Matches.pair (g u : SAV.GK k) :
    X.oldPair f kill Y W.J g u = product W a (group k g) (group k u) := by
  rw [X.old_pair_formula f kill Y _ (Finset.Subset.refl _),product,MRChecks.Local.top,← map_mul]
  apply sum_congr rfl
  intro I hi
  simp only [← h.coeff _ _ (mem_powerset.mp hi),← h.coeff _ (W.J \ I) sdiff_subset,
    h.pairing,map_sub]

theorem Matches.selected (S : Set (FinPlace (number k))) (g : G₀) :
    primitive W S a g = X.oldPrimitive f kill Y S ((group k).symm g) := by
  have eq : X.oldPair f kill Y W.J =
      fun x y => product W a (group k x) (group k y) :=
    funext fun x => funext fun y => h.pair x y
  unfold primitive QACorner.Projection.oldPrimitive
  rw [eq]

theorem Matches.solve (src : X.Source f kill Y S) (g u : G₀) :
    d1 (primitive W S a) g u = product W a g u := by
  obtain ⟨x,rfl⟩ := (group k).surjective g
  obtain ⟨y,rfl⟩ := (group k).surjective u
  rw [d1, ← map_mul,h.selected,h.selected,h.selected,MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,← h.pair]
  exact (X.primitive f kill Y S src).2.2.2.2 x y

variable (sx : Function.Surjective X.red) (sy : Function.Surjective Y.red)

def Matches.build (h : Matches f kill X Y ξ η a)
    (sx : Function.Surjective X.red) (sy : Function.Surjective Y.red)
    (src : X.Source f kill Y S) : Box W S a t z where
  twin := Twin.ofSides (LevelSide.make X ξ kill sx)
    (LevelSide.make Y η (Residue.dual_exponent f kill) sy)
  model := by
    intro g I hi
    change ((LevelSide.make X ξ kill sx).read ((LevelSide.make X ξ kill sx).cochain g) I,
      (LevelSide.make Y η _ sy).read ((LevelSide.make Y η _ sy).cochain g) I) = _
    rw [LevelSide.read _ _ _ _ _ hi,LevelSide.read _ _ _ _ _ hi,
      h.coeff _ I hi,MulEquiv.apply_symm_apply]
  lcX := LevelSide.continuous kill X ξ sx src.continuousX
  lcY := LevelSide.continuous (Residue.dual_exponent f kill) Y η sy src.continuousY
  lcB := by
    rw [funext (h.selected S)]
    exact (X.primitive f kill Y S src).2.1.comp_continuous (continuous_back k)
  outside := by
    intro q e out g hg
    refine ⟨LevelSide.inertia kill X ξ sx src.unramifiedX e out hg,
      LevelSide.inertia (Residue.dual_exponent f kill) Y η sy src.unramifiedY e out hg,?_⟩
    obtain ⟨g,hg,rfl⟩ := hg
    rw [h.selected]
    exact (X.primitive f kill Y S src).2.2.2.1 e out g hg
  solved := h.solve src

end QAProbe.Native
#print axioms QAProbe.Native.Matches.pair
#print axioms QAProbe.Native.Matches.selected
#print axioms QAProbe.Native.Matches.solve
#print axioms QAProbe.Native.Matches.build
