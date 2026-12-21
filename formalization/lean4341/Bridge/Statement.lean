import Bridge.CurveImage
import Bridge.Model
import Bridge.Stability
import Bridge.UnramifiedRecord
import OAI.NumberTheory.ShaAV.Statement.Selmer
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.GroupTheory.PGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Target Statement: `Theorem thm:irreducible` (`image-removal.tex` #L3-L12)

Non-vacuous statement of `thm:irreducible` (incorporating `thm:abelian-full` and
`cor:points`) built directly on `WeierstrassCurve ℚ`, `ECPoints.Curve.variety`,
`ECPoints.Curve.residual`, `ECPoints.Coef.standard`, `ECPoints.Ramification.Good`,
`North.{GQ,QB,loc,inertia,frob}`, and `OAI.NumberTheory.ShaAV.Statement.Selmer`.

Targets (with partial results labeled separately):
1. `TheoremSimultaneousStability`: simultaneous stability of `E(J) = E(ℚ)`,
   Mordell–Weil rank, `p^∞`-Selmer corank, and `Sha[p^∞]`-finiteness across all
   intermediate fields `J` of `F_φ / ℚ` (with probability → 1 in conductor order).
2. `TheoremCyclicExpMoments`: exponential moment convergence in cyclic degree `p`
   (`cor:points`).
3. `TheoremJointHaar`: for every fixed surjection `ℓ : G ↠ Multiplicative (ZMod (p^(k+1)))`,
   total-variation convergence of `(𝒜_χ, [𝕏_χ])` to the conditional skew-Hermitian
   Haar model `(𝒜_χ, [coker_𝒪 U])` over `ECPoints.Coef.standard p k`.
4. `TheoremIrreducible`: conjunction of (1), (2), and (3).

Once locked on `lean4341/main`, do not weaken these definitions or statements.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Statement

open Filter Topology MeasureTheory SAV
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve ECPoints.Coef ECPoints.Stability
open scoped Classical

/-! ## 1. Marked `G`-extensions of `ℚ` ordered by Kronecker–Weber conductor -/

/-- The `f`-th cyclotomic subfield `ℚ(ζ_f)` inside `North.QB`. -/
def cyclotomicSubfield (f : ℕ) : IntermediateField ℚ QB :=
  IntermediateField.adjoin ℚ {ζ : QB | ζ ^ f = 1}

/-- The Kronecker–Weber conductor of an abelian extension `F / ℚ`:
the least positive integer `f` with `F ⊆ ℚ(ζ_f)`. -/
def kwConductor (F : IntermediateField ℚ QB) : ℕ :=
  sInf {f : ℕ | 0 < f ∧ F ≤ cyclotomicSubfield f}

/-- A marked `G`-extension of `ℚ`: a continuous surjection `φ : GQ ↠ G`
with `G` carrying the discrete topology and `GQ` the Krull topology. -/
def MarkedExt (G : Type) [CommGroup G] [Fintype G] : Type :=
  letI : TopologicalSpace G := ⊥
  {φ : GQ →* G // Continuous φ ∧ Function.Surjective φ}

/-- The top Galois field `F_φ = QB^{ker φ}` cut out by `φ`. -/
def fixedField {G : Type} [CommGroup G] [Fintype G] (φ : MarkedExt G) :
    IntermediateField ℚ QB :=
  IntermediateField.fixedField φ.1.ker

/-- The intermediate field `J = F_φ^H = QB^{φ⁻¹(H)}` for a subgroup `H ≤ G`. -/
def intermediateField {G : Type} [CommGroup G] [Fintype G]
    (φ : MarkedExt G) (H : Subgroup G) : IntermediateField ℚ QB :=
  IntermediateField.fixedField (H.comap φ.1)

lemma finiteDimensional_intermediateField {G : Type} [CommGroup G] [Fintype G]
    (φ : MarkedExt G) (H : Subgroup G) :
    FiniteDimensional ℚ (intermediateField φ H) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hopen : IsOpen (φ.1 ⁻¹' ({1} : Set G)) :=
    (isOpen_discrete _).preimage φ.2.1
  have hmem : (φ.1.ker : Set GQ) ∈ 𝓝 (1 : GQ) :=
    hopen.mem_nhds (by simp)
  obtain ⟨K, hKfin, hKsub⟩ :=
    (krullTopology_mem_nhds_one_iff ℚ QB _).mp hmem
  have hle : intermediateField φ H ≤ K := by
    have hsub : K.fixingSubgroup ≤ H.comap φ.1 :=
      le_trans hKsub (fun g hg => by
        show φ.1 g ∈ H
        rw [MonoidHom.mem_ker.mp hg]
        exact H.one_mem)
    have hfix : IntermediateField.fixedField (H.comap φ.1) ≤
        IntermediateField.fixedField K.fixingSubgroup :=
      IntermediateField.fixedField_antitone hsub
    have hgal : IntermediateField.fixedField K.fixingSubgroup = K :=
      InfiniteGalois.fixedField_fixingSubgroup K
    exact hgal ▸ hfix
  have : FiniteDimensional ℚ K := hKfin
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

instance numberField_intermediateField {G : Type} [CommGroup G] [Fintype G]
    (φ : MarkedExt G) (H : Subgroup G) :
    NumberField (intermediateField φ H) where
  to_charZero := inferInstance
  to_finiteDimensional := finiteDimensional_intermediateField φ H

lemma fixedField_eq_bot {G : Type} [CommGroup G] [Fintype G] (φ : MarkedExt G) :
    fixedField φ = intermediateField φ ⊥ := rfl

instance numberField_fixedField {G : Type} [CommGroup G] [Fintype G] (φ : MarkedExt G) :
    NumberField (fixedField φ) :=
  numberField_intermediateField φ ⊥

/-- Marked `G`-extensions of `ℚ` with Kronecker–Weber conductor `≤ X`. -/
def MarkedSpace (G : Type) [CommGroup G] [Fintype G] (X : ℝ) : Set (MarkedExt G) :=
  {φ | (kwConductor (fixedField φ) : ℝ) ≤ X}

/-- Uniform probability of `P` on a sample set `S`. -/
def uniformProb {α : Type*} (S : Set α) (P : α → Prop) : ℝ :=
  (Nat.card {x : S | P x.1} : ℝ) / (Nat.card S : ℝ)

/-- Uniform expectation of `f` on a sample set `S`. -/
def uniformExpect {α : Type*} (S : Set α) (f : α → ℝ) : ℝ :=
  (∑' x : S, f x.1) / (Nat.card S : ℝ)

/-! ## 2. Simultaneous point, rank, Selmer corank, and `Sha[p^∞]` stability -/

/-- Simultaneous stability across every intermediate field `J = F_φ^H` of `F_φ / ℚ`. -/
def StabilityEvent {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (φ : MarkedExt G) : Prop :=
  haveI : Fact p.val.Prime := ⟨p.property⟩
  ∀ (H : Subgroup G),
    let J := intermediateField φ H
    -- (1) No new rational points: `E(J) = E(ℚ)` (via SAV scheme points, equiv to Weierstrass `extension`)
    Function.Surjective (up (variety E) ℚ J) ∧
    -- (2) Mordell–Weil rank stability
    Module.rank ℤ ((variety E).Point J) = Module.rank ℤ ((variety E).Point ℚ) ∧
    -- (3) `p^∞`-Selmer corank stability
    SAV.Selmer.corank p.val ((variety E).SelInf J p.val) =
      SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val) ∧
    -- (4) Finiteness of `Sha[p^∞]` transfers from `ℚ` to `J`
    (∀ κℚ, (variety E).KummerFormula ℚ p.val κℚ →
        Finite ((variety E).SelInf ℚ p.val ⧸ κℚ.range) →
      ∀ κJ, (variety E).KummerFormula J p.val κJ →
        Finite ((variety E).SelInf J p.val ⧸ κJ.range))

/-- Partial target (1): simultaneous point, rank, corank, and `Sha[p^∞]` stability. -/
def TheoremSimultaneousStability (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : Nat.Primes) (G : Type) [CommGroup G] [Fintype G] : Prop :=
  Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X) (StabilityEvent E p))
    atTop (nhds 1)

/-- Partial target (2): exponential moment convergence in cyclic degree `p` (`cor:points`). -/
def TheoremCyclicExpMoments (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) : Prop :=
  haveI : Fact p.val.Prime := ⟨p.property⟩
  let G := Multiplicative (ZMod p.val)
  ∀ u : ℝ, 0 < u →
    Tendsto
      (fun X : ℝ =>
        uniformExpect (MarkedSpace G X) (fun φ =>
          let F := fixedField φ
          Real.exp (u * ((Module.rank ℤ ((variety E).Point F)).toNat -
            (Module.rank ℤ ((variety E).Point ℚ)).toNat : ℝ))))
      atTop (nhds 1) ∧
    Tendsto
      (fun X : ℝ =>
        uniformExpect (MarkedSpace G X) (fun φ =>
          let F := fixedField φ
          Real.exp (u * ((SAV.Selmer.corank p.val ((variety E).SelInf F p.val)).toNat -
            (SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val)).toNat : ℝ))))
      atTop (nhds 1)

/-! ## 3. Cyclotomic twist `A_χ`, local profile `𝒜_χ`, and skew-Hermitian Haar model `ℋ_d` -/

/-- Complete `p`-adic cyclotomic integer ring `𝒪 = ℤ_p[ζ_{p^(k+1)}]` from `Bridge.Model`,
carrying its canonical `StarRing` involution `ζ ↦ ζ⁻¹` and uniformizer `C.π = ζ - 1`. -/
abbrev CycloRing (p : Nat.Primes) (k : ℕ) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (standard p.val k).A

/-- Skew-Hermitian `d × d` matrices over `𝒪 = CycloRing p k` divisible by `π = ζ - 1`. -/
def SkewHerm (p : Nat.Primes) (k d : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    AddSubgroup (Matrix (Fin d) (Fin d) (CycloRing p k)) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  { carrier := {M | (∀ i j, (standard p.val k).C.π ∣ M i j) ∧ M.conjTranspose = -M}
    zero_mem' := ⟨fun _ _ => dvd_zero _, by simp⟩
    add_mem' := fun {M N} hM hN => ⟨fun i j => dvd_add (hM.1 i j) (hN.1 i j), by
      rw [Matrix.conjTranspose_add, hM.2, hN.2, neg_add]⟩
    neg_mem' := fun {M} hM => ⟨fun i j => dvd_neg.mpr (hM.1 i j), by
      rw [Matrix.conjTranspose_neg, hM.2]⟩ }

/-- The `𝒪`-module cokernel `𝒪^d / U(𝒪^d)` of `U ∈ ℋ_d`. -/
abbrev skewCoker {p : Nat.Primes} {k d : ℕ} (U : SkewHerm p k d) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (Fin d → CycloRing p k) ⧸ LinearMap.range U.1.mulVecLin

/-- Residual generator dimension `d_M = dim_{𝔽_p}(M / (π, p) M)` for an `𝒪`-module `M`.
Since `p ∈ (π)` in `𝒪 = ℤ_p[ζ_{p^(k+1)}]`, `(π, p) = (π)` and the quotient is canonically
an `𝔽_p`-vector space. -/
def residualDim (p : Nat.Primes) (k : ℕ) (M : Type) [AddCommGroup M]
    [Module (CycloRing p k) M] : ℕ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  let I : Ideal (CycloRing p k) :=
    Ideal.span ({(standard p.val k).C.π, (p.val : CycloRing p k)} : Set (CycloRing p k))
  let Q := M ⧸ (I • (⊤ : Submodule (CycloRing p k) M))
  letI : Module (ZMod p.val) Q := AddCommGroup.zmodModule (fun q => by
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk (p.val • x) = 0
      rw [Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul (CycloRing p k)]
      exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top)
  Module.finrank (ZMod p.val) Q

/-- Zero-trace geometric point subgroup `ker(Φ_{p^(k+1)}(σ))` inside `E(ℚ̄)^{ZMod (p^(k+1))}`. -/
def twistGeomSubgroup (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ) :
    AddSubgroup (ZMod (p.val ^ (k + 1)) → (variety E).Point (AlgebraicClosure ℚ)) where
  carrier := {f | ∀ x : ZMod (p.val ^ (k + 1)),
    ∑ j : Fin p.val, f (x + (j.1 * p.val ^ k : ℕ)) = 0}
  zero_mem' x := by simp
  add_mem' {f g} hf hg x := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hf x, hg x, add_zero]
  neg_mem' {f} hf x := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hf x, neg_zero]

/-- Intrinsic specification of the cyclotomic twist `A_χ : SAV.AbVar ℚ` of
`E ⊗_ℤ ℤ[ζ_{p^(k+1)}]` by `ζ^{-χ}`: the connected kernel of
`Tr : Res_{F_χ/ℚ} E → Res_{F_χ'/ℚ} E`, with its canonical contragredient `𝒪`-module
action on `𝕏_χ = Sel_{p^∞}(A_χ/ℚ)^∨`. -/
structure CyclotomicTwistData (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : Nat.Primes) (k : ℕ) (χ : GQ →* Multiplicative (ZMod (p.val ^ (k + 1)))) where
  abVar : SAV.AbVar ℚ
  /-- Contragredient `𝒪`-module action on `𝕏_χ = Sel_{p^∞}(A_χ/ℚ)^∨`. -/
  dualMod :
    letI : Fact p.val.Prime := ⟨p.property⟩
    Module (CycloRing p k) (abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
  /-- Geometric identification `A_χ(ℚ̄) ≃ ker(Φ_{p^(k+1)}(σ))` inside `E(ℚ̄)^{ZMod (p^(k+1))}`. -/
  geomEquiv :
    abVar.Point (AlgebraicClosure ℚ) ≃+ twistGeomSubgroup E p k
  /-- Equivariance under `G_ℚ` (comparing `SAV.GK ℚ` via `AlgebraicClosure ℚ`). -/
  geomEquiv_gal :
    ∀ (e : AlgebraicClosure ℚ ≃ₐ[ℚ] QB) (σ : SAV.GK ℚ)
      (P : abVar.Point (AlgebraicClosure ℚ)) (x : ZMod (p.val ^ (k + 1))),
      let σQB : GQ := (e.symm.trans σ).trans e
      (geomEquiv (abVar.act σ P)).1 x =
        (variety E).act σ ((geomEquiv P).1 (x - Multiplicative.toAdd (χ σQB)))

/-- Local restriction `χ|_{G_q}` at a rational prime `q` via `North.loc q`. -/
def localChar {p : Nat.Primes} {k : ℕ} (q : Nat.Primes)
    (χ : GQ →* Multiplicative (ZMod (p.val ^ (k + 1)))) :
    GLoc q →* Multiplicative (ZMod (p.val ^ (k + 1))) :=
  χ.comp (loc q)

/-- Bad prime for `(E, p)`: either `q = p` or `E` does not have good reduction at `q`. -/
def IsBadPrime (E : WeierstrassCurve ℚ) (p q : Nat.Primes) : Prop :=
  q = p ∨ ¬ Ramification.Good E q

/-- Whether `χ` is ramified at a rational prime `q` (nontrivial on `North.inertia q`). -/
def IsRamifiedAt {p : Nat.Primes} {k : ℕ} (q : Nat.Primes)
    (χ : GQ →* Multiplicative (ZMod (p.val ^ (k + 1)))) : Prop :=
  ∃ g ∈ inertia q, localChar q χ g ≠ 1

/-- Residual Frobenius width `w_q = dim_{𝔽_p} E[p]^{Fr_q}` at a prime `q`. -/
def localWidth (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.ker (localRep E p q (frob q) - 1))

/-- Retained local-character profile `𝒜_χ = (A, (χ|_{G_q})_{q ∈ A'})` of `abelian.tex`,
where `A = {q ∤ p N_E : q ramified in χ ∧ w_q > 0}` and `A' = A ∪ {q | p N_E}`. -/
structure LocalProfile (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) where
  active : Set Nat.Primes
  chars : ∀ q : Nat.Primes, q ∈ active ∨ IsBadPrime E p q →
    GLoc q →* Multiplicative (ZMod (p.val ^ (k + 1)))

/-- Extract `𝒜_χ` from a character `χ`. -/
def profileOf (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (χ : GQ →* Multiplicative (ZMod (p.val ^ (k + 1)))) : LocalProfile E p k where
  active := {q | ¬ IsBadPrime E p q ∧ IsRamifiedAt q χ ∧ 0 < localWidth E p q}
  chars q _ := localChar q χ

/-- Isomorphism-class equivalence of `𝒪`-modules. -/
def SameIsoClass {R : Type*} [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  Nonempty (M ≃ₗ[R] N)

/-- Canonical `π`-adic topology on `𝒪 = CycloRing p k`. -/
@[instance_reducible]
def cycloTopology (p : Nat.Primes) (k : ℕ) : TopologicalSpace (CycloRing p k) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (Ideal.span ({(standard p.val k).C.π} : Set (CycloRing p k))).adicTopology

/-- Partial target (3): joint total-variation convergence of `(𝒜_χ, [𝕏_χ])` to the
conditional skew-Hermitian Haar model `(𝒜_χ, [coker_𝒪 U])` (`thm:abelian-full`),
with the canonical `π`-adic topology and Borel σ-algebra on `SkewHerm p k d`. -/
def TheoremJointHaar (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (G : Type) [CommGroup G] [Fintype G] : Prop :=
  haveI : Fact p.val.Prime := ⟨p.property⟩
  ∀ (k : ℕ),
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
      (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1)),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
        ∀ (B : LocalProfile E p k →
            (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
          (_hIso : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
            (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
            SameIsoClass (R := CycloRing p k) M N → (B prof M ↔ B prof N)),
          let actual :=
            uniformProb (MarkedSpace G X) (fun φ =>
              let tw := twist φ
              letI := tw.dualMod
              B (profileOf E p k (ℓ.comp φ.1))
                (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
          let model :=
            uniformExpect (MarkedSpace G X) (fun φ =>
              let tw := twist φ
              letI := tw.dualMod
              let d := residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
              (μHaar d {U : SkewHerm p k d |
                B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)}).toReal)
          |actual - model| < ε

/-! ## 4. Full target statement (`thm:irreducible`, `image-removal.tex` #L3-L12) -/

/-- Complete target statement of `thm:irreducible`: for odd prime `p`, elliptic curve `E / ℚ`
with irreducible `E[p]`, and nontrivial finite abelian `p`-group `G`, all three conclusions
(`TheoremSimultaneousStability`, `TheoremCyclicExpMoments`, and `TheoremJointHaar`) hold. -/
def TheoremIrreducible : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (_hp : 3 ≤ p.val)
    (_hi : (residual E p).IsIrreducible)
    (G : Type) [CommGroup G] [Fintype G] (_hG : IsPGroup p.val G) [Nontrivial G],
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    TheoremJointHaar E p G

end ECPoints.Statement

#check ECPoints.Statement.TheoremSimultaneousStability
#check ECPoints.Statement.TheoremCyclicExpMoments
#check ECPoints.Statement.TheoremJointHaar
#check ECPoints.Statement.TheoremIrreducible
#print axioms ECPoints.Statement.finiteDimensional_intermediateField
#print axioms ECPoints.Statement.residualDim
