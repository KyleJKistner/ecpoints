import MRField.Release.QAProbeNativePhase
import MRField.Release.QAProbeSingle

/-! A single normalized box supplies the finite state even without
a triple or a second nonanchor alternative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Inflation Panel Catalogue
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)


local instance QAProbeNativeStateAction : DistribMulAction (GK (Arch.number k)) (ZMod p) :=
  tateAction (Arch.number k) p

namespace Design
variable (D : Design F W) (u v : F.Vertex)

def Single : Prop := Nonempty (D.BoxAt u v)
def digits (g : G₀) : Archive.Coordinates.Digits W := fun H =>
  ((D.val u v g H.val).1,(D.val u v g H.val).2,D.reading u v g)

theorem digits_eq (T : Twin G₀ (Coeff.pi p t) D.z W) (e : ∀ g, ∀ I ⊆ W.J, T.pair g I = D.val u v g I)
    (g g' : G₀) :
    D.digits u v g = D.digits u v g' ↔
      T.X.cochain g = T.X.cochain g' ∧ T.Y.cochain g = T.Y.cochain g' ∧
      D.reading u v g = D.reading u v g' := by
  constructor
  · intro h
    have eq (H : Finset (Fin l)) (sub : H ⊆ W.J) : T.pair g H = T.pair g' H := by
      rw [e g H sub, e g' H sub]
      exact congrArg (fun d => (d.1,d.2.1)) (congrFun h ⟨H,mem_powerset.mpr sub⟩)
    exact ⟨T.X.unique _ _ (fun H sub => congrArg Prod.fst (eq _ sub)),
      T.Y.unique _ _ (fun H sub => congrArg Prod.snd (eq _ sub)),
      congrArg (fun d => d.2.2) (congrFun h ⟨W.J,mem_powerset.mpr (Subset.refl _)⟩)⟩
  rintro ⟨hx,hy,hb⟩
  funext H
  simp only [digits,← e _ _ (mem_powerset.mp H.prop), Twin.pair,hx,hy,hb]

namespace Single
variable {D u v} (d : D.Single u v)
include d

theorem stable (g a b : G₀) (eq : D.digits u v a = D.digits u v b) :
    D.digits u v (g*a) = D.digits u v (g*b) := by
  obtain ⟨Q⟩ := d
  let T := Q.twin
  have model := Q.model
  obtain ⟨hx,hy,hb⟩ := (D.digits_eq u v T model _ _).mp eq
  have dx := Q.equation g a
  have dy := Q.equation g b
  change d1 (D.reading u v) g a = T.oldCup g a at dx
  change d1 (D.reading u v) g b = T.oldCup g b at dy
  unfold d1 Twin.oldCup cup at dx dy
  rw [hy,hb] at dx
  exact (D.digits_eq u v T model _ _).mpr
    ⟨by rw [Side.cochain,MRChecks.Expansion.crossed,MRChecks.Expansion.crossed,
        show MRChecks.Expansion.old T.X.box a = _ from hx],
     by rw [Side.cochain,MRChecks.Expansion.crossed,MRChecks.Expansion.crossed,
        show MRChecks.Expansion.old T.Y.box a = _ from hy],
     sub_right_inj.mp (add_right_cancel (dx.trans dy.symm))⟩

theorem locally : IsLocallyConstant (D.digits u v) := by
  obtain ⟨Q⟩ := d
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [Q.lcX.eventually_eq g,Q.lcY.eventually_eq g,Q.lcB.eventually_eq g]
    with g' hx hy hb
  exact (D.digits_eq u v Q.twin Q.model _ _).mpr ⟨hx,hy,hb⟩

theorem inertia {g : G₀} (hg : g ∈ inertiaSet (QAProbe.allowed F ![u,v])) :
    D.digits u v g = D.digits u v 1 := by
  obtain ⟨Q⟩ := d
  obtain ⟨q,ρ,out,hg⟩ := hg
  have omitSite : finPlace (Arch.number k) ρ ∉ D.sites u v :=
    fun m => out (QAProbe.ReadingPlan.Single.support_le _ _ _ _ (D.le_support u v m))
  obtain ⟨hx,hy,hb⟩ := Q.outside q ρ omitSite g hg
  obtain ⟨hx',hy',hb'⟩ := Q.outside q ρ omitSite 1 (Subgroup.one_mem _)
  exact (D.digits_eq u v Q.twin Q.model _ _).mpr
    ⟨hx.trans hx'.symm,hy.trans hy'.symm,hb.trans hb'.symm⟩

end Single
end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.digits_eq
#print axioms QAProbe.Native.Design.Single.stable
#print axioms QAProbe.Native.Design.Single.locally
#print axioms QAProbe.Native.Design.Single.inertia
