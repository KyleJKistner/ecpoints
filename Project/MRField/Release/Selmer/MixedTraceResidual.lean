import MRField.Release.Selmer.MixedTraceModel

/-!
# Comparing integral and field normalizations on residual local classes

A residual local class may be a scalar multiple of the image of an
integral class. Only that image needs to have matching invariant. The
remaining continuous coboundary is invisible to both traces. This allows
independent choices of extensions to raw cochains.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedTrace

open Boundary Primitive ContinuousFibre ResidualRows Subcomplex

variable {Γ S k : Type*} [Group Γ] [Fintype S] [Field k]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {n : ℕ} {ω : Γ →* ZMod n} {χ₀ : Γ →* k}
  (T : Data A ω N O) (σ : ScalarRealization.Data A χ₀ N O)
  (θ : ZMod n →+* k)

/-- A residual class represented, up to a continuous coboundary, by a
multiple of a reduced integral class with the same local invariant. -/
def LocalLifts : Prop :=
  ∀ v (w : ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v)),
    ∃ (z : cycles (ω.comp (A.loc v)) (O v)) (c : k) (b : A.D v → k),
      LC₁ (O v) b ∧
      Bar.s1 (χ₀.comp (A.loc v)) b = w.val - c • (fun g i => θ (z.val g i)) ∧
      σ.inv v (fun g i => θ (z.val g i)) = θ (T.inv v z)

/-- Ordinary liftability of H² and compatibility of invariants suffice. -/
theorem localLifts_of_surjective
    (lift : ∀ v (w : ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v)),
      ∃ (z : cycles (ω.comp (A.loc v)) (O v)) (b : A.D v → k), LC₁ (O v) b ∧
        Bar.s1 (χ₀.comp (A.loc v)) b = w.val - (fun g i => θ (z.val g i)))
    (matchInv : ∀ v (z : cycles (ω.comp (A.loc v)) (O v)),
      σ.inv v (fun g i => θ (z.val g i)) = θ (T.inv v z)) : LocalLifts T σ θ := by
  intro v w
  obtain ⟨z,b,hb,he⟩ := lift v w
  exact ⟨z,1,b,hb,by rw [one_smul,he],matchInv v z⟩

omit [Fintype S] in
theorem reduce_cycle (char : ∀ g, θ (ω g) = χ₀ g) (v : S)
    (z : cycles (ω.comp (A.loc v)) (O v)) :
    (fun g i => θ (z.val g i)) ∈ ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v) := by
  have hz : LC₂ (O v) z.val ∧ d₂ (ω.comp (A.loc v)) z.val = 0 := z.property
  apply ScalarRealization.mem_cycles.mpr
  constructor
  · intro g i
    obtain ⟨U,hU,V,hV,e⟩ := hz.1 g i
    exact ⟨U,hU,V,hV,fun x hx y hy => congrArg θ (e x hx y hy)⟩
  · funext g i j
    simpa only [d₂,MonoidHom.comp_apply,map_sub,map_add,map_mul,char,Pi.zero_apply,map_zero]
      using congrArg θ (congrFun (congrFun (congrFun hz.2 g) i) j)

/-- When the residual invariant is injective on H², a single integral
cycle of invariant one per place suffices. Acyclic places require none. -/
theorem localLifts_of_generators (char : ∀ g, θ (ω g) = χ₀ g)
    (detect : ∀ v (w : ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v)),
      σ.inv v w.val = 0 → ∃ b, LC₁ (O v) b ∧ Bar.s1 (χ₀.comp (A.loc v)) b = w.val)
    (gen : ∀ v, (∀ w : ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v),
      σ.inv v w.val = 0) ∨ ∃ z : cycles (ω.comp (A.loc v)) (O v),
      θ (T.inv v z) = 1 ∧ σ.inv v (fun g i => θ (z.val g i)) = 1) :
    LocalLifts T σ θ := by
  intro v w
  rcases gen v with zero | ⟨z,hz,he⟩
  · obtain ⟨b,hb,e⟩ := detect v w (zero w)
    refine ⟨0,0,b,hb,by rw [zero_smul,sub_zero,e],?_⟩
    simp
    exact map_zero (σ.inv v)
  · let y : ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v) :=
      ⟨_,reduce_cycle θ char v z⟩
    let c := σ.inv v w.val
    have eq : σ.inv v (w - c • y).val = 0 := by
      change σ.inv v (w.val - c • (fun g i => θ (z.val g i))) = 0
      rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_eq_zero]
    obtain ⟨b,hb,e⟩ := detect v _ eq
    exact ⟨z,c,b,hb,e,he.trans hz.symm⟩

omit [Fintype S] in
private theorem local_zero [DecidableEq S] (t : A.Top k →ₗ[k] k)
    (ht : Descends A χ₀ t N O) (v : S) (b : A.D v → k) (hb : LC₁ (O v) b) :
    t (A.atPlace v (Bar.s1 (χ₀.comp (A.loc v)) b)) = 0 := by
  let B : ∀ w, A.D w → k := Pi.single v b
  have lc (w : S) : LC₁ (O w) (B w) := by
    by_cases e : w = v
    · subst w
      simpa [B] using hb
    · rw [show B w = 0 from Pi.single_eq_of_ne e _]
      exact (c1 k k (O w)).zero_mem
  have e : RawFibre.cob A χ₀ 0 B = -A.atPlace v (Bar.s1 (χ₀.comp (A.loc v)) b) := by
    apply Prod.ext
    · funext g i j
      simp [RawFibre.cob,Bar.s2,d₂,Sites.atPlace]
    · funext w g i
      by_cases hw : w = v
      · subst w
        simp [RawFibre.cob,Sites.restrict₂,Sites.atPlace,B]
      · simp [RawFibre.cob,Sites.restrict₂,Sites.atPlace,B,hw,Bar.s1]
  have f := ht 0 B (c2 k k N).zero_mem lc
  rw [e,map_neg,neg_eq_zero] at f
  exact f

omit [Fintype S] in
private theorem eval_class [DecidableEq S] (t : A.Top k →ₗ[k] k)
    (ht : Descends A χ₀ t N O) (v : S) (w z : A.D v → A.D v → k)
    (c : k) (b : A.D v → k) (hb : LC₁ (O v) b)
    (he : Bar.s1 (χ₀.comp (A.loc v)) b = w - c • z) :
    t (A.atPlace v w) = c • t (A.atPlace v z) := by
  have eq : A.atPlace v (Bar.s1 (χ₀.comp (A.loc v)) b) =
      A.atPlace v w - c • A.atPlace v z := by
    rw [he,← Sites.atPlace_smul]
    apply Prod.ext
    · simp [Sites.atPlace]
    · funext i
      by_cases hi : i = v
      · subst i
        simp [Sites.atPlace]
      · simp [Sites.atPlace,hi]
  have e := local_zero t ht v b hb
  rw [eq,map_sub,map_smul,sub_eq_zero] at e
  exact e

variable {B : Type*} [CommRing B] [Finite B] (hn : 0 < n)
  (φ : ZMod n →+* B) {ρ : B →+* k} (onto : Function.Surjective ρ)

/-- The two reductions agree on local cocycle families. No identification
of their extensions away from these cycles enters this comparison. -/
theorem on_local (char : ∀ g, ρ (φ (ω g)) = χ₀ g) (lift : LocalLifts T σ (ρ.comp φ))
    (w : ∀ v, ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v)) :
    reducedTrace A onto (T.trace hn φ) (0,fun v => (w v).val) =
      σ.base (0,fun v => (w v).val) := by
  classical
  rw [A.decompose,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  obtain ⟨z,c,b,hb,e,hz⟩ := lift v (w v)
  rw [eval_class _ (T.reduced_descends hn φ onto char) v _ _ c b hb e,
    eval_class _ σ.base_descends v _ _ c b hb e,σ.base_value,hz]
  exact congrArg (c • ·) (T.reduced_value hn φ onto v z)

end Selmer.MixedTrace

#print axioms Selmer.MixedTrace.localLifts_of_surjective
#print axioms Selmer.MixedTrace.localLifts_of_generators
#print axioms Selmer.MixedTrace.on_local
