import Bridge.PrimeExcisionTrace
import Bridge.CyclicOutside
import Bridge.CyclicDescent

/-!
# Absolute evaluation of a normalized marked scalar

Every normalized absolute representative descends after adjoining only
finitely many primes. Compare with the chosen marked embedding there,
then return to the original support by stability of the local trace.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

abbrev atQ (q : Nat.Primes) (e : qbar →+* Qpbar q) : GQp q →* GK Bottom :=
  Detection.bottom.comp (resQ e)

theorem atQ_continuous (q : Nat.Primes) (e : qbar →+* Qpbar q) : Continuous (atQ q e) :=
  (continuous_resQ e).subtype_mk _

theorem support (s : Set Nat.Primes) [Fintype s] (hp : p ∈ s)
    (z : ScalarRealization.cycles (tateLine Bottom p) (𝓝)) (h : z.val 1 1 = 0) :
    ∃ (t : Set Nat.Primes) (i : s ⊆ t)
      (w : ScalarRealization.cycles (character (i hp)) (𝓝)),
      t.Finite ∧ ∀ g a : GK Bottom, w.val (QuotientGroup.mk' (ramKernel (supQ t)) g)
        (QuotientGroup.mk' (ramKernel (supQ t)) a) = z.val g a := by
  obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
  obtain ⟨N,w,hw⟩ := finite_two hz
  let A : Set Nat.Primes := {q | ∀ (e : qbar →+* Qpbar q) (g : localGal Bottom e),
    g.val ∈ inertia q → resK Bottom e g ∈ N.toSubgroup}
  have hc : A ∈ cofinite := eventually_resK_mem Bottom
    (N.isOpen.mem_nhds (one_mem N.toSubgroup))
  let t := s ∪ Aᶜ
  have i : s ⊆ t := Set.subset_union_left
  have ker : ramKernel (supQ t) ≤ N.toSubgroup := by
    apply ramKernel_le_normal _ (N.toSubgroup.isClosed_of_isOpen N.isOpen)
    intro v hv
    have hv' : v.resPrime ∈ A := by_contra fun hn => hv (Or.inr hn)
    rintro _ ⟨a,ha,rfl⟩
    exact hv' (pointAt v) a ha
  have ft : t.Finite := (Set.toFinite s).union (show Aᶜ.Finite from hc)
  suffices ∃ w : ScalarRealization.cycles (character (i hp)) (𝓝),
      ∀ g a : GK Bottom, w.val (QuotientGroup.mk' (ramKernel (supQ t)) g)
        (QuotientGroup.mk' (ramKernel (supQ t)) a) = z.val g a from
    this.elim fun w hw => ⟨t,i,w,ft,hw⟩
  apply Cyclic.descend_gks (supQ t) (Detection.away (i hp)) hz hd
  intro g hg a
  let r := QuotientGroup.mk' N.toSubgroup
  have h1 : r g = 1 := (QuotientGroup.eq_one_iff _).mpr (ker hg)
  have he (x y) : z.val x y = w (r x) (r y) := (hw x y).symm
  constructor
  · rw [he,h1,← map_one r,← he,Cyclic.first_identity,h]
  · rw [he,h1,← map_one r,← he,Cyclic.second_identity,h,mul_zero]

variable (e : Embeddings) (M : Marks s) (hp : p ∈ s) (odd : 2 < p.val)

theorem global_value [Fintype s] (v : s)
    (z : ScalarRealization.cycles (tateLine Bottom p) (𝓝)) (h : z.val 1 1 = 0) :
    (normalized e M hp odd).inv v (fun g h => z.val
      (atQ v.val (e v.val) g) (atQ v.val (e v.val) h)) =
      Cyclic.evaluate (pointAt (finPlace Bottom (e v.val))) odd
        ((Cyclic.absoluteConditions Bottom p).cls z) := by
  obtain ⟨t,i,w,_,hw⟩ := support s hp z h
  let a := ScalarRealization.pull (atQ v.val (e v.val))
    (fun _ => (atQ_continuous _ _).continuousAt) (tateLine Bottom p) z
  let b := ScalarRealization.pull (loc e t v.val)
    (fun _ => (continuous_loc e _ _).continuousAt) (character (i hp)) w
  have hab : a.val = b.val := funext₂ fun g j => (hw (atQ v.val (e v.val) g)
    (atQ v.val (e v.val) j)).symm
  have e₁ := invariant_enlarge e hp odd M i v a b hab
  let q := QuotientGroup.mk' (ramKernel (supQ t))
  have he : ScalarRealization.pull q (fun _ => QuotientGroup.continuous_mk.continuousAt)
      (character (i hp)) w = z := Subtype.ext (funext₂ hw)
  have e₂ : Cyclic.inflate (supQ t) (Detection.away (i hp)) ((globalConditions (i hp)).cls w) =
      (Cyclic.absoluteConditions Bottom p).cls z :=
    (ScalarRealization.res_cls q (globalConditions (i hp)) (Cyclic.absoluteConditions Bottom p)
      (fun _ => QuotientGroup.continuous_mk.continuousAt) w).trans
        (congrArg (Cyclic.absoluteConditions Bottom p).cls he)
  have e₃ := compatible e (i hp) odd (old i v) ((globalConditions (i hp)).cls w)
  have e₄ := Cyclic.coordinate_inflation (supQ t) (Detection.away (i hp)) odd
    ((globalConditions (i hp)).cls w) (Detection.primeSites e t (old i v))
  rw [e₂] at e₄
  exact (normalized_inv e M hp odd v a).trans
    (e₁.trans (e₃.trans e₄))

end ECPoints.Global.Prime.Excision.Marked
#print axioms ECPoints.Global.Prime.Excision.Marked.global_value
