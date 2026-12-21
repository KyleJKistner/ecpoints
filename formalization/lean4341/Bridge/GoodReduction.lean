module
import all OAI.NumberTheory.RankCircuits.XL.Reef.Gulf
public import OAI.NumberTheory.RankCircuits.XL.Reef.Gulf

/-!
# A finite image for torsion of bounded orbit length

At a single good prime q the image of the points fixed by the nth power
of a Frobenius lift is finite. Reduction is injective on torsion of order
prime to q. We use the pinned internal local point map Reef.link.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ECPoints.Reduction
open OAI.NumberTheory.RankCircuits.XL Reef North
open Filter Polynomial WeierstrassCurve

variable {q : Nat.Primes} {D : WeierstrassCurve (ZMod q.val)}

theorem field_finite (K : Type) [Field K] {n : ℕ} (hn : 1 < n) :
    {x : K | x^n = x}.Finite := by
  have h : (X^n - X : K[X]) ≠ 0 := by
    intro hz
    have he := congrArg natDegree (sub_eq_zero.mp hz)
    simp at he
    exact hn.ne he.symm
  exact (finite_setOfPred_isRoot h).subset (fun x hx => by
    simp only [IsRoot.def,eval_sub,eval_pow,eval_X]
    exact sub_eq_zero.mpr hx)

theorem finite_xy {K : Type} [Field K] (C : WeierstrassCurve K)
    {s : Set K} (hs : s.Finite) :
    {P : Pt C | P.x ∈ s ∧ P.y ∈ s}.Finite := by
  let f : Pt C → Prop × K × K := fun P => (P = 0,P.x,P.y)
  apply Set.Finite.of_injOn (f := f)
    (t := Set.univ ×ˢ s ×ˢ s) (fun x hx => ⟨Set.mem_univ _,hx⟩)
  · intro x _ y _ he
    exact Pt.ext (Iff.of_eq (congrArg Prod.fst he))
      (congrArg (fun a => a.2.1) he) (congrArg (fun a => a.2.2) he)
  exact Set.finite_univ.prod (hs.prod hs)

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : WeierstrassCurve ℤ_[q]}

abbrev geometric (A : WeierstrassCurve ℚ) := Pt (spread A QB)
abbrev onPoints (A : WeierstrassCurve ℚ) (g : GQ) : AddMonoid.End (geometric A) :=
  Pt.act (g : QB →+* QB)

theorem reduce_both (h : Hosts E W) [(shoal W).IsElliptic] :
    ∃ f : geometric E →+ Pt (isle W),
      (∀ g : geometric E, ∀ m : ℕ, ¬q.val ∣ m → m • g = 0 → f g = 0 → g = 0) ∧
      (∀ P : geometric E, f (onPoints E (loc q (frob q)) P) =
        Island.fr (shoal W) (kL q) (f P)) ∧
      ∀ g ∈ inertia q, ∀ P : geometric E, f (onPoints E (loc q g) P) = f P := by
  obtain ⟨i,hi,he⟩ := Reef.link h
  let c := sea W
  refine ⟨c.reduce.comp i,?_,?_,?_⟩
  · intro P m hq hm hz
    apply hi
    rw [map_zero]
    apply c.reduce_inj (n := m) ((CharP.cast_eq_zero_iff (kL q) q.val m).not.mpr hq)
    · rw [← map_nsmul, hm, map_zero]
    · exact smul_zero _
    · rw [map_zero]
      exact hz
  · intro P
    change c.reduce (i (Pt.act _ P)) = _
    rw [← he]
    exact (c.spec_reduce _).unique (spec_frob (c.spec_reduce (i P)))

  · intro g hg P
    change c.reduce (i (Pt.act _ P)) = _
    rw [← he]
    exact (c.spec_reduce _).unique (spec_inertia hg (c.spec_reduce (i P)))

theorem reduce_frob (h : Hosts E W) [(shoal W).IsElliptic] :
    ∃ f : geometric E →+ Pt (isle W),
      (∀ g : geometric E, ∀ m : ℕ, ¬q.val ∣ m → m • g = 0 → f g = 0 → g = 0) ∧
      ∀ P : geometric E, f (onPoints E (loc q (frob q)) P) =
        Island.fr (shoal W) (kL q) (f P) := by
  obtain ⟨f,hi,hf,_⟩ := reduce_both h
  exact ⟨f,hi,hf⟩

end ECPoints.Reduction
#print axioms ECPoints.Reduction.reduce_both
#print axioms ECPoints.Reduction.reduce_frob
