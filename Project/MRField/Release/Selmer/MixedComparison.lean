import MRField.Release.Selmer.PairedRigidity
import MRField.Release.Selmer.RowsAlignment

/-!
# Comparison along a semilinear cochain map

The two rings have maps to a common residue field. No field section,
flatness or comparison of the auxiliary contractions is required.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedComparison
open Matrix Comparison Reduction

variable {E ι : Type*} [CommRing E] [StarRing E] [Fintype ι] [DecidableEq ι]
  {k : Type*} [Field k] {ρ : E →+* k} {t : E} {M : Matrix ι ι E}
  {W X Y P : Type*} [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
  [Module E W] [Module E X] [Module E Y] [Module E P]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module E (C i)]
  {d : W →ₗ[E] X} {δ : X →ₗ[E] Y} {g : Y →ₗ[E] C 0}
  {τ : ∀ i, C i →ₗ[E] C (i+1)} {j : P →ₗ[E] C 0}
  {h : (ι → E) →ₗ[E] X} {B : Cups δ} {T : Tail.Model d δ g τ j (action M)}

/-- Read the coordinate of a closed cochain against a representative
of the prescribed residual class using the original left cup. -/
theorem read
    (src : Presentation.IsPresentation (RingHom.ker ρ) t h B T)
    (fix : ∀ a, ρ (star a) = ρ a) (half : t+t = 1)
    (sk : ∀ x y, δ x ∈ RingHom.ker ρ • (⊤ : Submodule E Y) → g y = 0 →
      ρ (B.Q x y) = -ρ (B.P y x))
    (bd : ∀ y, g y = 0 → ∀ w, ρ (B.P y (d w)) = 0)
    (y : Y) (hy : g y = 0) (i : ι) (x : X)
    (align : ∃ w, x - (T.low.i₁ (Pi.single i 1) + d w) ∈
      RingHom.ker ρ • (⊤ : Submodule E X)) :
    ρ (B.P y x) = ρ (T.low.p₂ y i) := by
  let a := (Frame.ofContraction T.low).X i
  have closed : δ a ∈ RingHom.ker ρ • (⊤ : Submodule E Y) :=
    (Frame.ofContraction T.low).residual_cycle src.minimal i
  have err (v : X) (hv : v ∈ RingHom.ker ρ • (⊤ : Submodule E X)) :
      ρ (B.P y v) = 0 := by
    refine Submodule.smul_induction_on (p := fun z => ρ (B.P y z) = 0) hv ?_ ?_
    · intro r hr z _
      rw [B.pR,map_mul,fix,RingHom.mem_ker.mp hr,zero_mul]
    · intro u v hu hv
      rw [map_add,map_add,hu,hv,add_zero]
  obtain ⟨w,hw⟩ := align
  have first := err _ hw
  rw [map_sub,map_add,map_sub,map_add,bd _ hy,add_zero,sub_eq_zero] at first
  rw [first]
  change ρ (B.P y a) = _
  let v := T.low.p₂ y
  have top : g (T.low.i₂ v) = 0 := LinearMap.congr_fun T.incl_top v
  have h2 : T.low.i₂ v + δ (T.low.s₂ y) + T.s₃ (g y) = y :=
    LinearMap.congr_fun T.homotopy₂ y
  rw [hy,map_zero,add_zero] at h2
  have zero : ρ (B.Q (T.low.s₂ y) (δ a)) = 0 := by
    refine Submodule.smul_induction_on
      (p := fun z => ρ (B.Q (T.low.s₂ y) z) = 0) closed ?_ ?_
    · intro r hr z _
      rw [B.qR,map_mul,fix,RingHom.mem_ker.mp hr,zero_mul]
    · intro u v hu hv
      rw [map_add,map_add,hu,hv,add_zero]
  conv_lhs => rw [← h2,map_add,AddMonoidHom.add_apply,B.chain,map_add,zero,add_zero]
  have e := congrArg ρ (Excision.read B T.low (t := t) src.dual.1 v i)
  change ρ (Excision.product B t (T.low.i₂ v) a) = ρ (v i) at e
  rw [Excision.product,map_mul,map_sub,fix,sk _ _ closed top,sub_neg_eq_add,
    mul_add,← add_mul,← map_add,half,map_one,one_mul] at e
  exact e

variable {D : Type*} [CommRing D] {π : D →+* k} {φ : E →+* D}
  {Z : Type*} [AddCommGroup Z] [Module D Z]

omit [StarRing E] in
theorem filtered (square : ∀ r, π (φ r) = ρ r)
    (q : X →+ Z) (sm : ∀ r x, q (r • x) = φ r • q x)
    {x : X} (hx : x ∈ RingHom.ker ρ • (⊤ : Submodule E X)) :
    q x ∈ RingHom.ker π • (⊤ : Submodule D Z) := by
  refine Submodule.smul_induction_on
    (p := fun z => q z ∈ RingHom.ker π • (⊤ : Submodule D Z)) hx ?_ ?_
  · intro r hr y _
    rw [sm]
    exact Submodule.smul_mem_smul (RingHom.mem_ker.mpr ((square r).trans hr)) Submodule.mem_top
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

variable [StarRing D] {N : Matrix ι ι D} {u : D}
  {W' X' Y' P' : Type*} [AddCommGroup W'] [AddCommGroup X'] [AddCommGroup Y']
  [AddCommGroup P'] [Module D W'] [Module D X'] [Module D Y'] [Module D P']
  {C' : ℕ → Type*} [∀ i, AddCommGroup (C' i)] [∀ i, Module D (C' i)]
  {d' : W' →ₗ[D] X'} {δ' : X' →ₗ[D] Y'} {g' : Y' →ₗ[D] C' 0}
  {τ' : ∀ i, C' i →ₗ[D] C' (i+1)} {j' : P' →ₗ[D] C' 0}
  {h' : (ι → D) →ₗ[D] X'} {B' : Cups δ'} {U : Tail.Model d' δ' g' τ' j' (action N)}

/-- Compare the actual differentials while testing the pairings only over k. -/
theorem step
    (src : Presentation.IsPresentation (RingHom.ker ρ) t h B T)
    (dst : Presentation.IsPresentation (RingHom.ker π) u h' B' U)
    (φ : E →+* D) (one : X →+ X') (two : Y →+ Y')
    (sm : ∀ r y, two (r • y) = φ r • two y)
    (comm : ∀ x, two (δ x) = δ' (one x))
    (closed : ∀ y, g y = 0 → g' (two y) = 0)
    (fix : ∀ a, ρ (star a) = ρ a) (half : t+t = 1)
    (fix' : ∀ a, π (star a) = π a) (half' : u+u = 1)
    (sk : ∀ x y, δ x ∈ RingHom.ker ρ • (⊤ : Submodule E Y) → g y = 0 →
      ρ (B.Q x y) = -ρ (B.P y x))
    (bd : ∀ y, g y = 0 → ∀ w, ρ (B.P y (d w)) = 0)
    (sk' : ∀ x y, δ' x ∈ RingHom.ker π • (⊤ : Submodule D Y') → g' y = 0 →
      π (B'.Q x y) = -π (B'.P y x))
    (bd' : ∀ y, g' y = 0 → ∀ w, π (B'.P y (d' w)) = 0)
    (iso : ∀ x y, δ x ∈ RingHom.ker ρ • (⊤ : Submodule E Y) → g y = 0 →
      π (B'.P (two y) (one x)) = ρ (B.P y x))
    (align : Transport.Aligned U.low (RingHom.ker π)
      (fun i => one ((Frame.ofContraction T.low).X i))) :
    Transfer.Step (RingHom.ker π) (M.map φ) N := by
  let F := Frame.ofContraction T.low
  let P₁ := Transport.coords U.low (fun i => one (F.X i))
  let P₂ : Matrix ι ι D := Matrix.of fun b a => U.low.p₂ (two (F.Y a)) b
  refine ⟨P₁,P₂,?_, Transport.coords_id U.low align,?_⟩
  · apply Matrix.ext
    intro b a
    have e : U.low.p₂ (δ' (one (F.X a))) = N *ᵥ U.low.p₁ (one (F.X a)) :=
      LinearMap.congr_fun U.low.proj _
    change (N *ᵥ U.low.p₁ (one (F.X a))) b = _
    rw [← e,← comm,F.columns,map_sum,map_sum,Matrix.mul_apply]
    simp only [sm,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,P₂,Matrix.of_apply,
      Matrix.map_apply,mul_comm,F]
  · have z : (P₂-1).map (Ideal.Quotient.mk (RingHom.ker π)) = 0 := by
      apply Normalize.zero_mod_iff.mpr
      intro b a
      have hy : g (F.Y a) = 0 := LinearMap.congr_fun T.incl_top _
      have e := iso _ _ (F.residual_cycle src.minimal b) hy
      rw [read dst fix' half' sk' bd' _ (closed _ hy) b _ (align b),
        read src fix half sk bd _ hy b _ ⟨0,by
          rw [map_zero,add_zero]; change T.low.i₁ (Pi.single b 1) - T.low.i₁ (Pi.single b 1) ∈ _; rw [sub_self]; exact Submodule.zero_mem _⟩] at e
      have r : T.low.p₂ (F.Y a) = Pi.single a 1 := LinearMap.congr_fun T.low.retract₂ _
      rw [r] at e
      rw [RingHom.mem_ker,Matrix.sub_apply,map_sub,sub_eq_zero]
      by_cases hb : b = a <;> simp [P₂,Matrix.one_apply,Pi.single_apply,hb,Ne.symm,eq_comm] at e ⊢ <;> exact e
    rwa [Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero] at z

end Selmer.MixedComparison
#print axioms Selmer.MixedComparison.step
