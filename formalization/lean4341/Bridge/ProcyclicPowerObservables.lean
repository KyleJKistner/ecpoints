import Bridge.ProcyclicPowerStatementComparison

/-!
# Invariance of the two observables in the Haar statement

The empirical event is evaluated on an isomorphism class, and the
model contribution uses the dimension of the quotient by (π,p).
Both pass through a geometric comparison pointwise before averaging.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6700

namespace ECPoints.Global.RelativeVariety.StatementComparison
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement

variable {p : Nat.Primes} {k : ℕ}
local notation "J" => CycloRing p k
local notation "K" => Coef.standard p.val k

private theorem add_finrank {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (hM : Module (ZMod p.val) M) (hN : Module (ZMod p.val) N) (u : M ≃+ N) :
    letI := hM
    letI := hN
    Module.finrank (ZMod p.val) M = Module.finrank (ZMod p.val) N := by
  let := hM
  let := hN
  let t : M ≃ₗ[ZMod p.val] N := {u with map_smul' := ZMod.map_smul u}
  exact t.finrank_eq

theorem residualDim_eq {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (J) M] [Module (J) N] (e : M ≃ₗ[J] N) :
    residualDim p k M = residualDim p k N := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let I : Ideal (J) := Ideal.span ({(K).C.π, (p.val : J)} : Set (J))
  let t := Submodule.Quotient.equiv (I • (⊤ : Submodule (J) M))
    (I • (⊤ : Submodule (J) N)) e (by
      rw [Submodule.map_smul'',Submodule.map_top,LinearEquiv.range])
  exact @add_finrank p _ _ _ _ _ _ t.toAddEquiv


variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {ι : Type}
    (S : Set ι) (χ : ι → GQ →* Multiplicative (ZMod (p.val ^ (k+1))))
    (U : ∀ i, CyclotomicTwistData E p k (χ i))
    (D : ∀ i, Model E p k (Residues.decode p k (χ i)))
    {f : ∀ i, (U i).abVar.sch ⟶ (D i).variety.sch}
    (hf : ∀ i, Realizes (D i) (U i) (f i))
    (hc : ∀ i, RootAction (hf i)) (odd : 3 ≤ p.val)
local notation "T" => SAV.Selmer.QpZp p.val

include hf hc in
theorem model_eq (value : ι → ℕ → ℝ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    uniformExpect S (fun i =>
      letI := (U i).dualMod
      value i (residualDim p k ((U i).abVar.SelInf ℚ p.val →+ T))) =
    uniformExpect S (fun i =>
      letI := (D i).dualModule (K) odd
      value i (residualDim p k ((D i).variety.SelInf ℚ p.val →+ T))) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  apply congrArg (uniformExpect S)
  funext i
  let := (U i).dualMod
  let := (D i).dualModule (K) odd
  exact congrArg (value i) (residualDim_eq (dualLinear (hf i) odd (hc i)))


include hf hc in
theorem actual_eq
    (B : ι → (M : Type) → [AddCommGroup M] → [Module (J) M] → Prop)
    (hIso : ∀ i (M : Type) [AddCommGroup M] [Module (J) M]
      (N : Type) [AddCommGroup N] [Module (J) N],
      SameIsoClass (R := J) M N → (B i M ↔ B i N)) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    uniformProb S (fun i =>
      letI := (U i).dualMod
      B i ((U i).abVar.SelInf ℚ p.val →+ T)) =
    uniformProb S (fun i =>
      letI := (D i).dualModule (K) odd
      B i ((D i).variety.SelInf ℚ p.val →+ T)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  apply congrArg (uniformProb S)
  funext i
  let := (U i).dualMod
  let := (D i).dualModule (K) odd
  exact propext (hIso i _ _ ⟨dualLinear (hf i) odd (hc i)⟩)

end ECPoints.Global.RelativeVariety.StatementComparison

#print axioms ECPoints.Global.RelativeVariety.StatementComparison.residualDim_eq
#print axioms ECPoints.Global.RelativeVariety.StatementComparison.model_eq
#print axioms ECPoints.Global.RelativeVariety.StatementComparison.actual_eq
