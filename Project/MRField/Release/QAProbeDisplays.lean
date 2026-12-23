import MRField.Release.QAProbeRead

/-! From an old-option formula to the host Displays predicate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QAProbe
open MRField MRField.Sampling MRField.Sampling.Experiment.Axes.Panel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler
open MRField.Primes.Cells MRField.Symbols Local Finset IntermediateField
open MRChecks.Layout MRChecks.Cochains MRChecks.Tags MRChecks.Relabel
open MRField.Arrays MRField.Phase MRChecks.Fresh
open scoped Classical

section Formula
variable {I : Type} [DecidableEq I] {X : I → Type} {G Y : Type} {p : ℕ}
  {q u : Vertex I} {z : I} {S : Finset (Tag I)} {H : Finset I}
  {R : Rules X Y} {F : Set (Space I Y)}

/-- An old rule can inspect only the tags other than the moving prime.
The test element is passed separately, after the old data are fixed. -/
structure Formula (X : I → Type) (G : Type) (p : ℕ)
    (q : Vertex I) (z : I) (S : Finset (Tag I)) where
  eval : Options X → G → ZMod p
  old : ∀ v w, Coincide (S.erase (z,q z)) v w → eval v = eval w

namespace Formula
variable (f : Formula X G p q z S) (test : X z → G)

def applyAt (v : Options X) := f.eval v (test (v z (q z)))

def reading (hs : (z,q z) ∈ S)
    (zero : ∀ v, f.applyAt test v = 0 ↔ R.record v ∈ F) : Reading R p S F where
  value := f.applyAt test
  depends v w he := by
    unfold applyAt
    rw [f.old v w (fun i j hj => he i j (mem_of_mem_erase hj)),he z (q z) hs]
  zero := zero

theorem swap (hs : (z,q z) ∈ S) (zero : ∀ v, f.applyAt test v = 0 ↔ R.record v ∈ F)
    (v : Options X) (y : X z) (hz : z ∉ H) :
    Phase.values (f.reading test hs zero) q u z v y H =
      f.eval (permute X (turns q u H) v) (test y) := by
  have same (j : ℕ) : (turns q u H (z,j)).2 = j := by simp [turns,hz]
  have co : Coincide (S.erase (z,q z)) (permute X (turns q u H) (Phase.choose q z v y))
      (permute X (turns q u H) v) := by
    intro i j hj
    unfold permute Phase.choose
    by_cases hi : i = z
    · subst i
      have hj' : j ≠ q z := fun he => (mem_erase.mp hj).1 (by rw [he])
      rw [same,Function.update_self,Function.update_of_ne hj']
    rw [Function.update_of_ne hi]
  change f.eval _ (test (permute X (turns q u H) (Phase.choose q z v y) z (q z))) = _
  rw [f.old _ _ co]
  simp only [permute,same,Phase.choose,Function.update_self]

end Formula
end Formula

variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {n p : ℕ} [Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b ε : ℝ} {J l t B : ℕ} {E : Character k → Prop}
  {T : Series s c E a b J ε} (D : T.Family l)
  (he : 0 < ε) (hn : 1 < n) (C : ℕ → Fin l → Catalogue L)
  {Γ Λ : Type} {W : Plan p l Λ}
  {q u : Vertex (Fin l)} {z : Fin l} {S : Finset (Tag (Fin l))}
  {F U₀ : Set (Records l Γ Λ)} {Ω : Set (Observation W)}

def menus (d : ℕ) (z : Fin l) := Catalogue.marks (D.panels d) (C d z)

abbrev test (d : ℕ) (z : Fin l) :
    (D.rich he hn (menus D C)).X d z → GK (Arch.number k) :=
  fun y => incl h (Catalogue.point (D.panels d) (C d z) (hn := hn) (z := z) y)

variable (r : (D.rich he hn (menus D C)).Program Γ Λ)

/-- A single old formula on the original sample. On a retained grid it
agrees as a function of the Galois element with each corresponding sheet. -/
def computes (B t : ℕ) (q u : Vertex (Fin l)) (z : Fin l) (S : Finset (Tag (Fin l)))
    (F U₀ : Set (Records l Γ Λ)) (W : Plan p l Λ) (Ω : Set (Observation W)) :=
  ∀ᶠ d in atTop,
    let R := (r d).rules ((D.rich he hn (menus D C)).event d)
    ∃ f : Formula ((D.rich he hn (menus D C)).X d) (GK (Arch.number k)) p q z S,
      (∀ v, f.applyAt (test D he hn C d z) v = 0 ↔ R.record v ∈ F) ∧
      ∀ v, R.record v ∈ U₀ →
        ∃ T₀ : Archive W (GK (Arch.number k)), T₀.ReadyAt (D.panels d) (C d z) B t ∧
          T₀.observed ∈ Ω ∧ ∀ H ∈ W.J.powerset, ∀ g : GK L,
            f.eval (permute _ (turns q u H) v) (incl h g) =
              value (T₀.sheets (bits W.s.pads H) (bits W.s.cells H)) (incl h g)

theorem displays (hs : (z,q z) ∈ S) (hz : z ∉ W.J)
    (hc : computes D he hn C r B t q u z S F U₀ W Ω) :
    D.Displays he hn (menus D C) r (power n (Archive.bound W B))
      (cost n (Archive.bound W B) t s.S.card a) q u z S F U₀ W Ω := by
  filter_upwards [hc,(T.long.comp D.grows).eventually (eventually_ge_atTop 1)]
    with d hd hi
  obtain ⟨f,zero,hf⟩ := hd
  refine ⟨f.reading (test D he hn C d z) hs zero,fun v hv => ?_⟩
  obtain ⟨T₀,ht,mem,eq⟩ := hf v hv
  obtain ⟨Q,O,ho,hread⟩ := T₀.readings (D.panels d) hn z (Nat.ne_of_gt hi) ht
  refine ⟨Q,O,ho.symm ▸ mem,fun y H hh => ?_⟩
  exact (hread y H).trans ((eq H hh (Catalogue.point (D.panels d) (C d z)
    (hn := hn) (z := z) y)).symm.trans
      (f.swap (test D he hn C d z) hs zero v y (H := H) (u := u)
        (fun hz' => hz (mem_powerset.mp hh hz'))).symm)

end QAProbe
#print axioms QAProbe.Formula.swap
#print axioms QAProbe.displays
