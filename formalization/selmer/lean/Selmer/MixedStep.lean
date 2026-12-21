import Selmer.MixedRealization
/-!
# A common source with fixed residual coordinates

The differential and both parts of its contraction are chosen once.
The comparison below allows another ring and a fresh choice of
contraction. Only the ordinary global residual basis is fixed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel.Data
open ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
  ResidualSplitting Reduction ScalarRealization ScalarRealization.Compact
variable {E k : Type*} [CommRing E] [Field k]
variable {V W Γ S ι : Type*} [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : Γ →* E} {χ₀ : Γ →* k} {p : V →+ W}
  [Finite E]

variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  (D : MixedModel.Data red charts)


open Matrix Comparison

variable [Fintype ι] [DecidableEq ι] (b : Basis ι k (GlobalSelmer G))

variable {R U : Type*} [CommRing R] [StarRing R] [Finite R]
  [AddCommGroup U] [Module R U] {L' : Γ →* Module.End R U}
  {H : Diagram A L' N O} {f' : Translation.Form R U} {χ' : Γ →* R} {q : U →+ W}
  {red' : Chart.Transition q f' χ' f₀ χ₀ L' L₀}
  {charts' : Chart.Family q (RingHom.ker red'.ρ) f' χ' f₀ χ₀ H G}
  (D' : MixedModel.Data red' charts')


variable {D D' b} {M : Matrix ι ι E} {M' : Matrix ι ι R}
  {φ : E →+* R} {r : V →+ U}

set_option maxHeartbeats 1800000 in
theorem Realizes.step_of_cups (src : D.Realizes b M) (dst : D'.Realizes b M')
    (C : FibreMorphism.Data F H φ r) (scalar : ∀ a, red'.ρ (φ a) = red.ρ a)
    (sq : ∀ v, q (r v) = p v)
    (iso : ∀ x y, F.differential₁ x ∈ RingHom.ker red.ρ • (⊤ : Submodule E F.Y) →
      charts.tail.g y = 0 → red'.ρ (D'.cups.P (C.two y) (C.one x)) = red.ρ (D.cups.P y x)) :
    Transfer.Step (RingHom.ker red'.ρ) (M.map φ) M' := by
  letI := RingHom.ker_isMaximal_of_surjective red'.ρ red'.surj
  obtain ⟨h,T,model,rep⟩ := src
  obtain ⟨h',T',model',rep'⟩ := dst
  refine MixedComparison.step model model' φ C.one C.two C.two_smul C.comm₁
    (fun y hy => (charts'.tail.criterion _).mpr
      (C.closed y ((charts.tail.criterion _).mp hy)))
    D.fix D.half_spec D'.fix D'.half_spec D.sk D.bd D'.sk D'.bd
    iso ?_
  intro i
  refine Transfer.align_global H G D'.nil.choose_spec
    (fun v => (charts' v).terms) D'.ker red'.act (fun v => (charts' v).low)
    red'.onto (fun v => (charts' v).compare) _ _ ?_ ?_ ?_
  · rw [← C.comm₁]
    exact MixedComparison.filtered scalar C.two C.two_smul
      ((Frame.ofContraction T.low).residual_cycle model.minimal i)
  · exact (Frame.ofContraction T'.low).residual_cycle model'.minimal i
  · obtain ⟨z,a,hz⟩ := rep i
    obtain ⟨z',a',hz'⟩ := rep' i
    obtain ⟨w,hw⟩ := (global_exact G (z-z')).mp (by rw [map_sub,hz,hz',sub_self])
    refine ⟨w,?_⟩
    rw [hw,Submodule.coe_sub,a,a']
    exact congrArg (· - (q ∘ (T'.low.i₁ (Pi.single i 1)).val.1)) (funext fun g => (sq ((T.low.i₁ (Pi.single i 1)).val.1 g)).symm)

end Selmer.MixedModel.Data
