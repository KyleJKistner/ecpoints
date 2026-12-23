import MRField.Release.Selmer.ArithDualPT
import MRField.Release.Selmer.ArithDualLocal
import MRField.Release.Selmer.MixedTraceResidual

/-!
# Detecting scalar compact boundaries with one integral local class

Scalar reciprocity and global scalar cohomological dimension imply that
a nonzero functional on the top compact group detects all boundaries.
Consequently the residual duality tests require neither agreement on raw
tables nor exact normalization of the invariant at each place. A single
integral scalar class of nonzero reduced invariant suffices.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ScalarRealization ScalarRealization.Compact Subcomplex

variable {k Γ S : Type*} [Field k] [Group Γ] [Fintype S]
  {N : Γ → Filter Γ} {A : Sites Γ S} {χ : Γ →* k}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (H : Conditions χ N) (K : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
  (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (cont v) a) = 0)
  (ex : Exact H K cont I) (van : Vanishing χ N)
  {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr N O)

include recip ex van kill in
theorem trace_kernel {z : A.Top k} (hz : z ∈ Z A χ N O) (nz : tr z ≠ 0)
    (y : A.Top k) (hy : y ∈ Z A χ N O) (ty : tr y = 0) : y ∈ B A χ N O := by
  let u := (Data.ofLocal A H K cont I recip).base
  let w := u z • y - u y • z
  have hw : w ∈ Z A χ N O := (Z A χ N O).sub_mem
    ((Z A χ N O).smul_mem _ hy) ((Z A χ N O).smul_mem _ hz)
  have ew : u w = 0 := by
    rw [show w = u z • y - u y • z from rfl,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have eq := zero_on_B kill (scalar_kernel H K cont I recip van ex hw ew)
  unfold w at eq
  rw [map_sub,map_smul,map_smul,ty,smul_zero,zero_sub,neg_eq_zero,smul_eq_mul] at eq
  exact scalar_kernel H K cont I recip van ex hy ((mul_eq_zero.mp eq).resolve_right nz)

omit [Fintype S] in
theorem local_closed (w : ∀ v, cycles (χ.comp (A.loc v)) (O v)) :
    ((0,fun v => (w v).val) : A.Top k) ∈ Z A χ N O := by
  refine ⟨(c3 k k N).zero_mem,fun v => (mem_cycles.mp (w v).property).1,?_,?_⟩
  · funext g h i j; simp [d₃]
  · intro v g h i
    exact congrFun (congrFun (congrFun (mem_cycles.mp (w v).property).2 g) h) i

variable {n : ℕ} {ω : Γ →* ZMod n}

/-- Existence of an invariant-one class over ℤ/n, for instance at p,
suffices. There is no comparison with a separately chosen field invariant. -/
theorem witness [Finite k] (T : MixedTrace.Data A ω N O)
    (hn : 0 < n) (θ : ZMod n →+* k) (char : ∀ g, θ (ω g) = χ g)
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (nz : θ (T.inv v z) ≠ 0) :
    ∃ y ∈ Z A χ N O, T.trace hn θ y ≠ 0 := by
  classical
  let b : cycles (χ.comp (A.loc v)) (O v) :=
    ⟨_,MixedTrace.reduce_cycle θ char v z⟩
  let u : ∀ i, cycles (χ.comp (A.loc i)) (O i) := Pi.single v b
  have e : ((0,fun i => (u i).val) : A.Top k) =
      A.atPlace v (fun g i => θ (z.val g i)) := by
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i = v
    · subst i
      simp [u,Sites.atPlace]
      rfl
    · simp [u,Sites.atPlace,hi]
  exact ⟨_,local_closed u,by rw [e,T.value]; exact nz⟩

variable {W : Type*} [AddCommGroup W] [Module k W] [StarRing k] [TrivialStar k]
  {L : Γ →* Module.End k W} {f : Translation.Form k W}
  (G : Diagram A L N O)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (detect : ∀ z ∈ Z A χ N O, tr z = 0 → z ∈ B A χ N O)

include recip detect in
theorem tate_of_cohomology (hi : ∀ v, Function.Injective (I v))
    (dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := f) (fun g => sim (A.loc v g))))
    (a : AtOne A W) (ca : Cycle A L O a)
    (test : ∀ b, Cycle A L O b → tate A L f tr a b = 0) :
    ∃ w, a = bd A L w := by
  let σ := Data.ofLocal A H K G.loc I
    (show ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) x) = 0
      from recip)
  apply nondegenerate_of_places f σ (placeDual H sim G K I recip hi dual) a ca
  intro b cb
  let x (v : S) : placeCycles (L.comp (A.loc v)) (O v) :=
    ⟨a v,ca.1 v,congrFun ca.2 v⟩
  let y (v : S) : placeCycles (L.comp (A.loc v)) (O v) :=
    ⟨b v,cb.1 v,congrFun cb.2 v⟩
  let w (v : S) := localCycle (G.action v) (χ := χ.comp (A.loc v)) (f := f)
    (fun g => sim (A.loc v g)) (x v) (y v)
  exact zero_on_B σ.base_descends (detect _ (local_closed w) (test b cb))

end Selmer.ArithDual

#print axioms Selmer.ArithDual.trace_kernel
#print axioms Selmer.ArithDual.witness
#print axioms Selmer.ArithDual.tate_of_cohomology
