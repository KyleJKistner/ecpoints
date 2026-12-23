import MRField.Release.Selmer.ExcisionTraceChain

/-!
# Comparison of normalized scalar traces in (A.5)

The compact trace on the target pulls back to a trace on the source.
Its local normalization depends only on the sum of the invariants of
the pullbacks of scalar cocycles. Equality of these sums gives equality
on all compact cycles and a homotopy on all continuous cochains.

The last section compares the two arrows directly. In particular,
neither an intermediate trace nor a perfect pairing on the extra
unramified groups is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Arrow
open Boundary Primitive Filter ScalarRealization ScalarRealization.Compact TraceExtension

variable {Γ G S T k : Type*} [Group Γ] [Group G] [Field k]
    {A : Sites Γ S} {B : Sites G T} (s : Arrow A B)
    {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {M : G → Filter G} {P : ∀ v, B.D v → Filter (B.D v)}
    (hs : s.Continuous N O M P) {χ : Γ →* k}

abbrev Family (A : Sites Γ S) (χ : Γ →* k) (O : ∀ v, A.D v → Filter (A.D v)) :=
  ∀ v, cycles (χ.comp (A.loc v)) (O v)

/-- Local pullback of a cocycle. The square identifies the two actions. -/
def localCycle (v : T) (a : cycles (χ.comp (A.loc (s.j v))) (O (s.j v))) :
    cycles ((χ.comp s.φ).comp (B.loc v)) (P v) :=
  ⟨fun g h => a.val (s.r v g) (s.r v h),by
    have e : (χ.comp s.φ).comp (B.loc v) = (χ.comp (A.loc (s.j v))).comp (s.r v) := by
      ext g
      simp only [MonoidHom.comp_apply,s.square]
    rw [e]
    exact (pull (s.r v) (hs.loc v) _ a).property⟩

/-- The induced map on local continuous H². -/
def localClass (v : T) (L : Conditions (χ.comp (A.loc (s.j v))) (O (s.j v)))
    (K : Conditions ((χ.comp s.φ).comp (B.loc v)) (P v)) : L.H2 →ₗ[k] K.H2 :=
  let f : cycles (χ.comp (A.loc (s.j v))) (O (s.j v)) →ₗ[k]
      cycles ((χ.comp s.φ).comp (B.loc v)) (P v) :=
    { toFun := s.localCycle hs v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (LinearMap.range L.cob).liftQ (K.cls.comp f) (by
    rintro _ ⟨b,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.comp_apply,K.cls_zero]
    refine ⟨fun g => b.val (s.r v g),fun g => (hs.loc v g).eventually (b.property _),?_⟩
    funext g h
    change d₁ _ _ g h = d₁ _ b.val (s.r v g) (s.r v h)
    simp only [d₁,MonoidHom.comp_apply,map_mul,s.square])

theorem localClass_apply (v : T) (L : Conditions (χ.comp (A.loc (s.j v))) (O (s.j v)))
    (K : Conditions ((χ.comp s.φ).comp (B.loc v)) (P v))
    (a : cycles (χ.comp (A.loc (s.j v))) (O (s.j v))) :
    s.localClass hs v L K (L.cls a) = K.cls (s.localCycle hs v a) := rfl

variable [Fintype T]

def term (E : Data B (χ.comp s.φ) M P) (w : Family A χ O) (v : T) :=
  E.inv v (fun g h => (w (s.j v)).val (s.r v g) (s.r v h))

variable (R : Type*) [CommRing R] [Algebra k R] [FiniteDimensional k R]

theorem local_normalization (E : Data B (χ.comp s.φ) M P) (w : Family A χ O) :
    E.trace R (s.top R (change A (algebraMap k R) (0,fun v => (w v).val))) =
      algebraMap k R (∑ v, s.term E w v) := by
  let z : B.Local k := fun v g h => (w (s.j v)).val (s.r v g) (s.r v h)
  change E.trace R (change B (algebraMap k R) (0,z)) = _
  rw [scalar_value,E.base_local]
  rfl

section Single
variable [Fintype S] (D : Data A χ N O) (E : Data B (χ.comp s.φ) M P)

/-- Local comparison is tested on scalar cocycles, before any extension
of the coefficients. -/
def Compatible : Prop :=
  ∀ w : Family A χ O, ∑ v, s.term E w v = ∑ v, D.inv v (w v).val

variable (van : Vanishing χ N)
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))

include hs van cont

theorem trace_eq (sum : s.Compatible D E)
    (z : A.Top R) (hz : z ∈ Z A (twist R χ) N O) :
    E.trace R (s.top R z) = D.trace R z := by
  apply unique_trace D van cont (s.descends hs (ξ := twist R χ) (E.descends R)) _ hz
  intro w
  rw [LinearMap.comp_apply,s.local_normalization,sum]

theorem homotopy (sum : s.Compatible D E) :
    ∃ H : (Index4 A → R) →ₗ[R] R, ∀ z ∈ C A R N O,
      E.trace R (s.top R z) - D.trace R z = H (outgoing A (twist R χ) z) := by
  apply (homotopic_iff ((E.trace R).comp (s.top R)) (D.trace R)).mpr
  intro z hz
  exact s.trace_eq hs R D E van cont sum z hz

end Single

/-- The invariant of the target pulled back to a functional on
the corresponding source H². It vanishes if that group vanishes. -/
def contribution (E : Data B (χ.comp s.φ) M P) (v : T)
    (L : Conditions (χ.comp (A.loc (s.j v))) (O (s.j v))) : L.H2 →ₗ[k] k :=
  let f : cycles (χ.comp (A.loc (s.j v))) (O (s.j v)) →ₗ[k] k :=
    { toFun := fun a => E.inv v (s.localCycle hs v a).val
      map_add' := fun a b => map_add (E.inv v) (s.localCycle hs v a).val
        (s.localCycle hs v b).val
      map_smul' := fun r a => map_smul (E.inv v) r (s.localCycle hs v a).val }
  (LinearMap.range L.cob).liftQ f (by
    rintro _ ⟨b,rfl⟩
    have h := E.boundary v (fun g => b.val (s.r v g))
      (fun g => (hs.loc v g).eventually (b.property _))
    rw [LinearMap.mem_ker,← h]
    apply congrArg (E.inv v)
    funext g l
    change d₁ _ b.val (s.r v g) (s.r v l) = _
    simp only [d₁,Bar.s1,MonoidHom.comp_apply,s.square,map_mul])

theorem contribution_cls (E : Data B (χ.comp s.φ) M P) (v : T)
    (L : Conditions (χ.comp (A.loc (s.j v))) (O (s.j v))) (w : Family A χ O) :
    s.contribution hs E v L (L.cls (w (s.j v))) = s.term E w v := rfl

theorem contribution_ofLocal
    (H : Conditions (χ.comp s.φ) M)
    (K : ∀ v, Conditions ((χ.comp s.φ).comp (B.loc v)) (P v))
    (cont : ∀ v g, Tendsto (B.loc v) (P v g) (M (B.loc v g)))
    (I : ∀ v, (K v).H2 →ₗ[k] k)
    (recip : ∀ a : H.H2, ∑ v, I v (res (B.loc v) H (K v) (cont v) a) = 0)
    (v : T) (L : Conditions (χ.comp (A.loc (s.j v))) (O (s.j v))) :
    s.contribution hs (Data.ofLocal B H K cont I recip) v L =
      (I v).comp (s.localClass hs v L (K v)) := by
  apply LinearMap.ext
  intro a
  obtain ⟨z,rfl⟩ := L.cls_surjective a
  exact Data.ofLocal_inv B H K cont I recip v (s.localCycle hs v z)

private theorem vanish {D : Type*} [AddCommGroup D] [Module k D]
    (h : Subsingleton D) (f : D →ₗ[k] k) (x : D) : f x = 0 := by
  rw [h.elim x 0,map_zero]

section SingleH2
variable [Fintype S] (D : Data A χ N O) (E : Data B (χ.comp s.φ) M P)
    (L : ∀ v, Conditions (χ.comp (A.loc v)) (O v))

def invariant (v : S) : (L v).H2 →ₗ[k] k :=
  (LinearMap.range (L v).cob).liftQ
    ((D.inv v).comp (cycles (χ.comp (A.loc v)) (O v)).subtype) (by
      rintro _ ⟨b,rfl⟩
      exact D.boundary v b.val b.property)

/-- Omission removes places where continuous H² of the unramified
source vanishes. On every retained place it preserves the invariant. -/
theorem omission (inj : Function.Injective s.j)
    (extra : ∀ v ∉ Set.range s.j, Subsingleton (L v).H2)
    (old : ∀ v, s.contribution hs E v (L (s.j v)) = invariant D L (s.j v)) :
    s.Compatible D E := by
  intro w
  apply Fintype.sum_of_injective s.j inj
  · intro v hv
    exact vanish (extra v hv) (invariant D L v) ((L v).cls (w v))
  · intro v
    rw [← s.contribution_cls hs E v (L (s.j v)),old]
    rfl

/-- Inflation keeps the place set. At an added place only the source
unramified H² has to vanish. The target H² can be nonzero. -/
theorem inflation (bij : Function.Bijective s.j)
    (places : ∀ v, s.contribution hs E v (L (s.j v)) = invariant D L (s.j v) ∨
      Subsingleton (L (s.j v)).H2) : s.Compatible D E := by
  apply s.omission hs D E L bij.1
  · intro v hv
    exact False.elim (hv (bij.2 v))
  · intro v
    rcases places v with h|h
    · exact h
    · apply LinearMap.ext
      intro a
      exact (vanish h _ a).trans (vanish h _ a).symm

end SingleH2

section TwoTargets
variable {J U : Type*} [Group J] [Fintype U] {D : Sites J U}
    (t : Arrow A D) {V : J → Filter J} {Q : ∀ v, D.D v → Filter (D.D v)}
    (ht : t.Continuous N O V Q)
    (E : Data B (χ.comp s.φ) M P) (F : Data D (χ.comp t.φ) V Q)

/-- Both lower arrows read the same sum of local scalar invariants. -/
def EqualSum : Prop :=
  ∀ w : Family A χ O, ∑ v, s.term E w v = ∑ u, t.term F w u

/-- Compare omission with inflation. The retained places have matching
invariants on the source H². Only the intermediate unramified local H²
must vanish at the added places. -/
theorem omit_inflate (L : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
    (i : T ↪ U)
    (old : ∀ v (a : ∀ p, (L p).H2),
      s.contribution hs E v (L (s.j v)) (a (s.j v)) =
        t.contribution ht F (i v) (L (t.j (i v))) (a (t.j (i v))))
    (extra : ∀ u ∉ Set.range i, Subsingleton (L (t.j u)).H2) :
    s.EqualSum (O := O) t E F := by
  intro w
  apply Fintype.sum_of_injective i i.injective
  · intro u hu
    exact vanish (extra u hu) (t.contribution ht F u (L (t.j u)))
      ((L (t.j u)).cls (w (t.j u)))
  · intro v
    exact old v (fun p => (L p).cls (w p))

variable (van : Vanishing χ N)
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
include hs ht van cont

/-- Comparison on continuous compact cycles over the coefficient algebra.
No trace data on the intermediate complex enter the statement. -/
theorem compare (agree : s.EqualSum (O := O) t E F)
    (z : A.Top R) (hz : z ∈ Z A (twist R χ) N O) :
    E.trace R (s.top R z) = F.trace R (t.top R z) := by
  apply Compact.unique van cont (s.descends hs (ξ := twist R χ) (E.descends R))
    (t.descends ht (ξ := twist R χ) (F.descends R)) _ hz
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,s.local_normalization,t.local_normalization,
    agree w]

/-- The lower-row comparison in (A.5), as a cochain homotopy. -/
theorem compare_homotopy (agree : s.EqualSum (O := O) t E F) :
    ∃ H : (Index4 A → R) →ₗ[R] R, ∀ z ∈ C A R N O,
      E.trace R (s.top R z) - F.trace R (t.top R z) = H (outgoing A (twist R χ) z) := by
  apply (homotopic_iff ((E.trace R).comp (s.top R)) ((F.trace R).comp (t.top R))).mpr
  intro z hz
  exact s.compare hs R t ht E F van cont agree z hz

end TwoTargets

#print axioms localClass
#print axioms contribution_ofLocal
#print axioms omission
#print axioms inflation
#print axioms omit_inflate
#print axioms trace_eq
#print axioms homotopy
#print axioms compare
#print axioms compare_homotopy

end Selmer.ExcisionTrace.Arrow
