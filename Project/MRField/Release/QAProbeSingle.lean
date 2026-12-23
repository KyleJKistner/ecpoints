import MRField.Release.QAProbeReference

/-! A finite state for one old box. Only the modeled coefficients of
the two old cochains and the solvability of their scalar cup enter.
No inertia switches, ends or second nonanchor choice are needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
namespace QAProbe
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

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (u v : F.Vertex)
  [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

structure Single : Prop where
  twin : ∃ T, P.Models F u v T
  solution : P.solvable F u v

def digits (g : G₀) : Archive.Coordinates.Digits W := fun H =>
  ((P.pair F u v g H.val).1,(P.pair F u v g H.val).2,P.reading F u v g)

theorem digits_eq (T : Twin G₀ (Coeff.pi p t) P.z W) (e : P.Models F u v T)
    (g g' : G₀) :
    P.digits F u v g = P.digits F u v g' ↔
      T.X.cochain g = T.X.cochain g' ∧ T.Y.cochain g = T.Y.cochain g' ∧
      P.reading F u v g = P.reading F u v g' := by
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
variable {P F u v} (d : P.Single F u v)
include d

theorem stable (g a b : G₀) (eq : P.digits F u v a = P.digits F u v b) :
    P.digits F u v (g*a) = P.digits F u v (g*b) := by
  obtain ⟨T,model⟩ := d.twin
  obtain ⟨hx,hy,hb⟩ := (P.digits_eq F u v T model _ _).mp eq
  have dx := P.equation F u v T model d.solution g a
  have dy := P.equation F u v T model d.solution g b
  unfold d1 Twin.oldCup cup at dx dy
  rw [hy,hb] at dx
  exact (P.digits_eq F u v T model _ _).mpr
    ⟨by rw [Side.cochain,MRChecks.Expansion.crossed,MRChecks.Expansion.crossed,
        show MRChecks.Expansion.old T.X.box a = _ from hx],
     by rw [Side.cochain,MRChecks.Expansion.crossed,MRChecks.Expansion.crossed,
        show MRChecks.Expansion.old T.Y.box a = _ from hy],
     sub_right_inj.mp (add_right_cancel (dx.trans dy.symm))⟩

theorem locally : IsLocallyConstant (P.digits F u v) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have aux (H : ↥W.J.powerset) : ∀ᶠ g' in nhds g,
      P.pair F u v g' H.val = P.pair F u v g H.val :=
    (P.red.pair_lc F P.z P.ht u v H.val).eventually_eq g
  filter_upwards [eventually_all.mpr aux, (P.solved F u v d.solution).1.locally.eventually_eq g]
    with g' h h'
  funext H
  rw [digits,digits,h H,h']

omit d act in
theorem support_le (F : r.Panel e.event) (u v : F.Vertex) (H : Finset (Fin l))
    {w : Site k} (mem : faceSupport F u v H w) : QAProbe.allowed F ![u,v] w := by
  rcases mem with (h | h) | ⟨j,eq⟩ | ⟨j,_,eq⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨0,j,eq⟩)
  exact .inr (.inr ⟨1,j,eq⟩)

theorem inertia (hs : badPlaces A p ⊆ s.S) {g : G₀}
    (hg : g ∈ inertiaSet (QAProbe.allowed F ![u,v])) :
    P.digits F u v g = P.digits F u v 1 := by
  obtain ⟨q,ρ,out,hg⟩ := hg
  have omitSite : ¬ P.sites F u v (finPlace (Arch.number k) ρ) :=
    fun m => out (support_le _ _ _ _ (P.sites_le F u v _ m))
  have eq := (P.solved F u v d.solution).1.inertia ρ omitSite hg
  funext H
  have hout : ¬ faceSupport F u v H.val (finPlace (Arch.number k) ρ) :=
    fun m => out (support_le _ _ _ _ m)
  simp only [digits,pair,eq,P.red.pair_quiet F P.z P.ht hs u v _ ρ hout hg,
    P.red.pair_quiet F P.z P.ht hs u v _ ρ hout (Subgroup.one_mem _)]

end Single
end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.digits_eq
#print axioms QAProbe.ReadingPlan.Single.stable
#print axioms QAProbe.ReadingPlan.Single.locally
#print axioms QAProbe.ReadingPlan.Single.support_le
#print axioms QAProbe.ReadingPlan.Single.inertia
