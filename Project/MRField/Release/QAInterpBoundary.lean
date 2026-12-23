import MRField.Release.QAInterpPrepared

/-! Finite local conditions at all levels of the original trace lattice.
They survive both the shifts and division by the order of a face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace QAInterp
open MRField MRField.Orbit SAV MRChecks.Power MRChecks.Raw Finset
open scoped Classical
variable {k : Type} [Field k] (A : AbVar k)
  {p t m l M : ℕ} [hp : Fact p.Prime]
  {V : Type} (places : V → Set (GK k)) (ψ : V → GK k → Indices p t)

theorem boundary_conditions (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    (agree : ∀ v, ∀ g ∈ places v, φ g = ψ v g) (c : Trace A p t) :
    (fun g => scalar p t (φ g)⁻¹ • actionOn A p t g c - c) ∈
      conditions A places ψ := by
  intro n
  refine ⟨?_,fun v => ⟨c.val n,fun g hg => ?_⟩⟩
  · change IsLocallyConstant (fun g =>
      scalar p t (φ g)⁻¹ • untwisted (pointAction A k) p t g (c.val n) - c.val n)
    simp only [scalar_smul]
    exact ((twist (LastStep p t) (pointAction A k) φ hc).boundary_crossed (c.val n)).1
  rw [← agree v g hg]
  rfl

theorem continuous_digits {x : GK k → Trace A p t} (hx : x ∈ conditions A places ψ)
    (n : ℕ) :
    IsLocallyConstant (fun g => (Submodule.Quotient.mk (x g) :
      Dig (Coeff.pi p t) n (Trace A p t))) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hx n).1 g] with h he
  exact (value_eq _ _ n).mp he

variable [NumberField k] (G : Grid k p m t l M) (u v : Fin l → Fin M)
  (side : Bool) (c : Trace A p t)

local notation "X" => shifted G u v (actSign p t side) (actionOn A p t)
  (values A G u v side) c

theorem shifted_conditions (S : Finset (Fin l))
    (hit : atLayer A p t (m+1) (G.χ (vertex u v S)))
    (agree : ∀ i, ∀ g ∈ places i, atVertex G u v side S g = ψ i g) :
    X S ∈ conditions A places ψ := by
  have hc : values A G u v side S ∈ conditions A places ψ := by
    rw [values,point,dite_eq_left hit]
    exact common_local A _ places ψ agree
  have hd := boundary_conditions A places ψ (atVertex G u v side S)
    (signed_lc _ _ _) agree c
  have eq : X S = Coeff.pi p t • values A G u v side S -
      (fun g => scalar p t (atVertex G u v side S g)⁻¹ • actionOn A p t g c - c) := by
    funext g
    rw [Pi.sub_apply,sub_sub_eq_add_sub]
    change Coeff.pi p t • values A G u v side S g -
      scalar p t (atVertex G u v side S g)⁻¹ • actionOn A p t g c + c = _
    rw [Pi.smul_apply]
    abel
  rw [eq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hc) hd

theorem divided_conditions (B H : Finset (Fin l))
    (hit : ∀ S ⊆ H, atLayer A p t (m+1) (G.χ (vertex u v (B ∪ S))))
    (agree : ∀ S ⊆ H, ∀ i, ∀ g ∈ places i, atVertex G u v side (B ∪ S) g = ψ i g)
    {y : GK k → Trace A p t} (hy : diff X B H = Coeff.pi p t ^ #H • y) :
    y ∈ conditions A places ψ := by
  apply conditions_sat
  refine ⟨#H,?_⟩
  rw [← hy]
  exact preserves X B H _ fun S hS =>
    shifted_conditions A places ψ G u v side c _ (hit S hS) (agree S hS)

end QAInterp
#print axioms QAInterp.boundary_conditions
#print axioms QAInterp.continuous_digits
#print axioms QAInterp.shifted_conditions
#print axioms QAInterp.divided_conditions
