import MRField.Release.QAInterpBox

/-! Translate the size input to ordinary finite-level crossed homomorphisms
on the host fibre. No inverse-limit space occurs in that input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Orbit SAV MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p t : ℕ} [hp : Fact p.Prime] {V : Type}
    (places : V → Set (GK k)) (ψ : V → GK k → Indices p t) (I : Set (GK k))

/- Local boundary tests at all levels are already saturated. -/
omit [NumberField k] in
theorem conditions_sat : sat (Coeff.pi p t) (conditions A places ψ) ≤ conditions A places ψ := by
  rintro x ⟨m,h⟩ n
  have e (y : Trace A p t) (b : ℕ) : (Coeff.pi p t ^ b • y).val (n+b) = y.val n := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ' (Coeff.pi p t),mul_smul,← Nat.add_assoc]
      exact ((Coeff.pi p t ^ b • y).prop.2 (n+b)).trans ih
  refine ⟨sat_continuous A places ψ ⟨m,h⟩ n,fun v => ?_⟩
  obtain ⟨y,hy⟩ := (h (n+m)).2 v
  exact ⟨y,fun g hg => (e (x g) m).symm.trans (hy g hg)⟩

variable (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)

/-- A finite-level target. On places v take the local action ψ v.
The global twist φ is arbitrary since delta kills these coefficients. -/
def First (hc : IsLocallyConstant φ) : Set (GK k → Change.fibre A p t k) :=
  {z | (Change.model A φ hc).crossed z ∧
    (∀ g, Change.D A p t k (z g) = 0) ∧
    (∀ v, ∃ y : Change.fibre A p t k, ∀ g ∈ places v,
      z g = scalar p t (ψ v g)⁻¹ • untwisted (pointAction A k) p t g y - y) ∧
    ∀ g ∈ I, z g = 0}

omit [NumberField k] in
theorem first_action (hc : IsLocallyConstant φ) (g : GK k) (x : Trace A p t) :
    (actionOn A p t g x).val 1 = (Change.model A φ hc).act g (x.val 1) := by
  have hd : delta p t (Geom A) (x.val 1) = 0 :=
    (pi_smul _).symm.trans ((x.prop.2 0).trans x.prop.1)
  apply Subtype.ext
  funext i
  exact congrArg ((pointAction A k).act g)
    ((Orbit.constant p t hd i).trans (Orbit.constant p t hd ((φ g)⁻¹ * i)).symm)

omit [NumberField k] in
theorem first_lift (hc : IsLocallyConstant φ) (a : pool A places ψ I) :
    ∃ z ∈ First A places ψ I φ hc, ∃ x : GK k → Trace A p t,
      reduce (Coeff.pi p t) x = a.val ∧ ∀ g, z g = (x g).val 1 := by
  obtain ⟨x,⟨⟨hl,hi⟩,he⟩,eq⟩ := Submodule.mem_map.mp a.prop
  obtain ⟨y,hy,w,hw,hyx⟩ := Submodule.mem_sup.mp hl
  have ly := conditions_sat A places ψ hy
  have xy (g : GK k) : (x g).val 1 = (y g).val 1 := by
    have hz := (value_zero (w g) 1).mpr ((pi_mem _).mp hw g)
    rw [← hyx,Pi.add_apply]
    exact (congrArg ((y g).val 1 + ·) hz).trans (add_zero _)
  let z := fun g => (x g).val 1
  refine ⟨z,⟨⟨?_,?_⟩,?_,?_,?_⟩,x,eq,fun _ => rfl⟩
  · rw [show z = fun g => (y g).val 1 from funext xy]
    exact (ly 1).1
  · intro g h
    have heq : actionOn A p t g (x h) + (x g - x (g*h)) ∈ multiples (Coeff.pi p t) 1 _ :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp he g) h
    have hz := (value_zero _ 1).mpr heq
    change (actionOn A p t g (x h)).val 1 + ((x g).val 1 - (x (g*h)).val 1) = 0 at hz
    rw [first_action A φ hc,← add_sub_assoc,sub_eq_zero,add_comm] at hz
    exact hz.symm
  · intro g
    exact (pi_smul (z g)).symm.trans (((x g).prop.2 0).trans (x g).prop.1)
  · intro v
    obtain ⟨u,hu⟩ := (ly 1).2 v
    exact ⟨u,fun g hg => (xy g).trans (hu g hg)⟩
  intro g hg
  exact (value_zero (x g) 1).mpr ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hi g) hg)

omit [NumberField k] in
theorem first_embedding (hc : IsLocallyConstant φ) :
    Nonempty (pool A places ψ I ↪ First A places ψ I φ hc) := by
  choose z hz x hx hv using first_lift A places ψ I φ hc
  refine ⟨⟨fun a => ⟨z a,hz a⟩,?_⟩⟩
  intro a b he
  apply Subtype.ext
  rw [← hx a,← hx b]
  funext g
  exact (value_eq _ _ 1).mp ((hv a g).symm.trans
    ((congrFun (congrArg Subtype.val he) g).trans (hv b g)))

omit [NumberField k] in
theorem finite_list {d : ℕ} (hc : IsLocallyConstant φ)
    [Finite (First A places ψ I φ hc)] (bound : Nat.card (First A places ψ I φ hc) ≤ 2^d) :
    ∃ list : Fin d → GK k, Detects (Coeff.pi p t) (actionOn A p t) (conditions A places ψ) I list := by
  obtain ⟨f⟩ := first_embedding A places ψ I φ hc
  have hf : Finite (pool A places ψ I) := Finite.of_injective f f.injective
  unfold pool at hf
  exact choose_list _ _ _ _ ((Nat.card_le_card_of_injective f f.injective).trans bound)

end QAInterp
#print axioms QAInterp.conditions_sat
#print axioms QAInterp.first_lift
#print axioms QAInterp.first_embedding
#print axioms QAInterp.finite_list
