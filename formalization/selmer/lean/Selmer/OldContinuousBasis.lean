import Selmer.OldContinuousModel
import Selmer.RowsGlobal

/-!
# Independence of the old global classes after inflation

A full residual basis in the old fibre stays independent on its global
components. Pulling those components back through a surjective group
map then preserves independence modulo principal cochains. On any
enlarged support where they are admissible, the expected cardinality
is sufficient for the global basis test.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.OldContinuous
open Filter Boundary ContinuousFibre ResidualSplitting ResidualRows Bar

variable {R W Γ S ι k V : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Group Γ]
    [Field k] [AddCommGroup V] [Module k V]
    {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {L : Γ →* Module.End R W} {L₀ : Γ →* Module.End k V}
    (F : Diagram A L N O) (G : Diagram A L₀ N O)
    [Fintype ι] [DecidableEq ι] {m : Ideal R} [m.IsMaximal] {n : ℕ} [Finite R]
    {ρ : R →+* k} {p : W →+ V} (low : ∀ v, LowTerms p (F.pos v) (G.pos v))
    (h : (ι → R) →ₗ[R] F.X) (one : Classes m F.differential₀ F.differential₁ h)
    (smul : ∀ a x, p (a • x) = ρ a • p x)
    (nil : m^n = ⊥) (projective : ∀ v, (F.pos v).Terms)
    (ker : ∀ x, p x = 0 ↔ x ∈ m • (⊤ : Submodule R W))
    (act : ∀ g x, p (L g x) = L₀ g (p x))
    (surj : Function.Surjective p) (onto : Function.Surjective ρ)
    (residue : m = RingHom.ker ρ) (compare : ∀ v, LocalComparison (G.pos v))

include one smul nil projective ker act onto in
theorem residual_closed (a : ι → k) : G.differential₁ (columns F G low h a) = 0 := by
  choose b hb using fun i => onto (a i)
  have e : ρ ∘ b = a := funext hb
  have he : columns F G low h a = ⟨_,reduce_one F G low (h b)⟩ := by
    apply Subtype.ext
    rw [← e,columns_apply F G low h smul]
  rw [he]
  exact (reduce_cycle F G low nil projective ker act _).mpr (one.cycle b)

include one smul nil projective ker act surj onto residue compare in
theorem independent (a : ι → k) (x : V)
    (principal : d0 L₀ x = (columns F G low h a).val.1) : a = 0 := by
  have hc := residual_closed F G low h one smul nil projective ker act onto a
  obtain ⟨z,hz⟩ := lift_principal G compare _ hc x principal
  obtain ⟨t,ht⟩ := lift_bottom F G low surj z
  choose b hb using fun i => onto (a i)
  have e : ρ ∘ b = a := funext hb
  have hm : b ∈ m • (⊤ : Submodule R (ι → R)) := by
    apply one.indep b t
    rw [← one_zero_iff F nil projective ker]
    change oneAdd A p ((h b).val - BarSymmetry.bottom A L t.val.1 t.val.2) = 0
    rw [map_sub,sub_eq_zero,← columns_apply F G low h smul,e,bottom_map A act,ht]
    exact (congrArg Subtype.val hz).symm
  rw [← e]
  refine Submodule.smul_induction_on (p := fun z : ι → R => ρ ∘ z = 0) hm ?_ ?_
  · intro r hr v _
    have hr' : ρ r = 0 := RingHom.mem_ker.mp (show r ∈ RingHom.ker ρ by rwa [← residue])
    funext i
    simp [hr']
  · intro v w hv hw
    funext i
    exact (map_add ρ _ _).trans (by rw [show ρ (v i) = 0 from congrFun hv i,
      show ρ (w i) = 0 from congrFun hw i,add_zero];rfl)

variable {Λ S' : Type*} [Group Λ] {A' : Sites Λ S'} {N' : Λ → Filter Λ}
    {O' : ∀ v, A'.D v → Filter (A'.D v)} {L' : Λ →* Module.End k V}
    (J : Diagram A' L' N' O') (π : Λ →* Γ)
    (gl : (ι → k) →ₗ[k] (Λ → V))
    (agree : ∀ i g, gl (Pi.single i 1) g = p ((h (Pi.single i 1)).val.1 (π g)))

include agree in
omit [Finite R] in
theorem columns_inflated (a : ι → k) (g : Λ) :
    gl a g = (columns F G low h a).val.1 (π g) := by
  let r : G.X →ₗ[k] V := (LinearMap.proj (π g)) ∘ₗ LinearMap.fst k _ _ ∘ₗ G.X.subtype
  have e : (LinearMap.proj g) ∘ₗ gl = r ∘ₗ columns F G low h := by
    apply (Pi.basisFun k ι).ext
    intro i
    rw [Pi.basisFun_apply]
    change gl (Pi.single i 1) g = (columns F G low h (Pi.single i 1)).val.1 (π g)
    rw [agree,column_apply]
    rfl
  exact LinearMap.congr_fun e a

include low one smul nil projective ker act surj onto residue compare agree in
theorem basis_inflated [Finite k] (πonto : Function.Surjective π)
    (compatible : ∀ g, L' g = L₀ (π g))
    (admissible : ∀ a, gl a ∈ selmerCycles J)
    (size : Nat.card (GlobalSelmer J) = Nat.card (ι → k)) : GlobalBasis J gl := by
  let z := gl.codRestrict (selmerCycles J) admissible
  let C := (classOfGlobal J) ∘ₗ z
  have inj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    obtain ⟨x,hx⟩ := (global_exact J (z a)).mp ha
    apply independent F G low h one smul nil projective ker act surj onto residue compare a x
    funext g
    obtain ⟨g,rfl⟩ := πonto g
    rw [← columns_inflated F G low h π gl agree]
    change L₀ (π g) x - x = gl a g
    rw [← compatible]
    exact congrFun hx g
  letI : Finite (GlobalSelmer J) := (Nat.card_pos_iff.mp (show 0 < Nat.card (GlobalSelmer J)
    by rw [size]; exact Nat.card_pos)).2
  have bij := (Nat.bijective_iff_injective_and_card C).mpr ⟨inj,size.symm⟩
  exact ⟨LinearEquiv.ofBijective C bij,fun a => ⟨z a,rfl,rfl⟩⟩

end Selmer.OldContinuous

#print axioms Selmer.OldContinuous.independent
#print axioms Selmer.OldContinuous.basis_inflated

namespace Selmer.OldContinuous.Columns
open Boundary ContinuousFibre Reduction ResidualSplitting
variable {R W Γ S ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Group Γ]
    {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {L : Γ →* Module.End R W} {F : Diagram A L N O}
    [Fintype ι] [DecidableEq ι]

def linear (x : Columns F ι) : (ι → R) →ₗ[R] F.X :=
  (Pi.basisFun R ι).constr R x.col

theorem linear_single (x : Columns F ι) (i : ι) :
    x.linear (Pi.single i 1) = x.col i := by
  rw [← Pi.basisFun_apply,linear,Basis.constr_basis]

theorem linear_ofClosed (h : (ι → R) →ₗ[R] F.X) (hc : ∀ a, F.differential₁ (h a) = 0) :
    (ofClosed h hc).linear = h := by
  apply (Pi.basisFun R ι).ext
  intro i
  rw [Pi.basisFun_apply,linear_single]
  rfl

variable {K P : Type*} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
  {g : F.Y →ₗ[R] C 0} {d : ∀ i, C i →ₗ[R] C (i+1)} {f : P →ₗ[R] C 0}
  {D : (ι → R) →ₗ[R] K}

theorem classes_ofModel (T : Tail.Model F.differential₀ F.differential₁ g d f D) (zero : D = 0)
    (I : Ideal R) :
    Classes I F.differential₀ F.differential₁ (ofModel T zero).linear := by
  rw [ofModel,ofContraction,linear_ofClosed]
  exact OldContinuous.classes T.low zero I

theorem classes_ofCard [Finite R] (T : Tail.Model F.differential₀ F.differential₁ g d f D)
    (size : Nat.card (Cohomology F.differential₀ F.differential₁) = Nat.card (ι → R))
    (I : Ideal R) :
    Classes I F.differential₀ F.differential₁ (ofCard T size).linear :=
  classes_ofModel T (zero_of_card T.low size) I

end Selmer.OldContinuous.Columns

#print axioms Selmer.OldContinuous.Columns.classes_ofModel
#print axioms Selmer.OldContinuous.Columns.classes_ofCard
