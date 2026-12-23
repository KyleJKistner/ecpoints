import MRField.Release.QAProbeOldFace

/-! Sitewise inertia calculations for an arbitrary list of old faces.
The character equality uses the panel factorization. It requires no
comparison at Frobenius and no extra corner. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Interpolation MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

namespace Panel
variable (j : Fin l) (ht : t ≤ m) (side : Bool) (c₀ : Trace A p t)

variable (D : Marks k) {n d : ℕ} {i' : Fin l}

theorem omitted_character (z : F.Vertex) (y : F.OptionAt i')
    (hn : F.prime (z i') ≠ F.prime y) :
    F.χ z (D.τ (F.prime y)) = 1 := by
  apply QAInterp.unramified
  apply outside_ram F _ _ (prime_out F y)
  intro k
  by_cases he : k = i'
  · subst k
    exact hn
  exact F.distinct _ _ he

theorem reading_at (z : F.Vertex) (i' : Fin l) :
    reading (F.prime (z i')) (Arch.idele k (F.χ z)) =
      reading (F.prime (z i')) (r.each (z i')) := by
  let w := F.prime (z i')
  have anchor : reading w (r.anchor F.rest) = 1 := by
    rw [Experiment.Axes.anchor,map_mul,Ray.silent.mpr (mt (@e.fixed.2 _) (F.outside (z i'))),
      one_mul,map_prod]
    refine prod_eq_one fun d _ => Ray.silent.mpr fun bad => ?_
    have hh := (s.s.ok _ (F.rest d).prop.2 (F.rest d).val.2).1.2 bad
    exact F.previous (z i') d ((mem_insert.mp hh).resolve_right (F.outside (z i')))
  simp only [Experiment.Axes.Panel.χ,Experiment.character,MulEquiv.apply_symm_apply,
    Experiment.Axes.Panel.put,Experiment.Axes.assembled,map_mul,map_prod]
  rw [anchor,one_mul,prod_eq_single i']
  · intro u _ hu
    exact Ray.silent.mpr fun bad => (Cond.mem_ram _ _).mp bad (F.unramified (z u) (z i') hu)
  simp

theorem same_inertia (z z' : F.Vertex) (eq : z i' = z' i') :
    F.χ z (D.τ (F.prime (z i'))) = F.χ z' (D.τ (F.prime (z i'))) := by
  have he : F.prime (z i') ∉ Cond.ram (Arch.idele k (F.χ z / F.χ z')) := by
    apply Ray.silent.mp
    rw [map_div,map_div,reading_at,eq,reading_at,div_self']
  have hv := QAInterp.unramified D _ _ he
  rw [Char.div_apply] at hv
  exact (div_eq_one_iff_eq ((F.χ z').ne_zero _)).mp hv

/-- Common colors at i' give one extra digit for the shifted value. -/
theorem edge_level (hs : badPlaces A p ⊆ s.S)
    {lists : Bool → Fin d → SAV.GK k} {z z' : F.Vertex}
    (recEq : recordPair D F n lists z = recordPair D F n lists z')
    (eq : z i' = z' i') (y : F.OptionAt i') :
    representative F j ht side c₀ z (D.τ (F.prime y)) -
      representative F j ht side c₀ z' (D.τ (F.prime y)) ∈
        multiples (Coeff.pi p t) (n+1) (Trace A p t) := by
  by_cases act : F.prime (z i') = F.prime y
  · rw [← act]
    let g := D.τ (F.prime (z i'))
    have ew := signed_eq side (layer_order F j ht z) (layer_order F j ht z') g
      (same_inertia F D _ _ eq)
    have hv := congrFun (congrArg Prod.fst (congrFun recEq side)) i'
    change (Submodule.Quotient.mk (QAInterp.point A p t m side (F.χ z) g) :
      Dig (Coeff.pi p t) n (Trace A p t)) =
      Submodule.Quotient.mk (QAInterp.point A p t m side (F.χ z') (D.τ (F.prime (z' i')))) at hv
    rw [← eq] at hv
    obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp hv
    refine ⟨b,?_⟩
    change representative F j ht side c₀ z g - representative F j ht side c₀ z' g = _
    rw [representative,representative,ew,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,
      pow_succ' (Coeff.pi p t) n,mul_smul,← hb,smul_sub]
  have quiet := good_marks A p D hs (F.outside y)
  rw [representative_zero F j ht side c₀ _ _ quiet (omitted_character F D z y act),
    representative_zero F j ht side c₀ _ _ quiet
      (omitted_character F D z' y (eq ▸ act)),sub_zero]
  exact Submodule.zero_mem _

def normAt (z : F.Vertex) (i' : Fin l) (depth : ℕ) : Prop :=
  let g := D.τ (F.prime (z i'))
  QAInterp.point A p t m side (F.χ z) g -
    digit (signed side (F.χ z) (layer_order F j ht z) g)⁻¹ • c₀ ∈
      multiples (Coeff.pi p t) depth (Trace A p t)

theorem small_at (hs : badPlaces A p ⊆ s.S) (z : F.Vertex)
    (hn : normAt F j ht side c₀ D z i' n) :
    representative F j ht side c₀ z (D.τ (F.prime (z i'))) ∈
      multiples (Coeff.pi p t) (n+1) (Trace A p t) := by
  obtain ⟨b,hb⟩ := hn
  refine ⟨b,?_⟩
  have quiet := good_marks A p D hs (F.outside (z i'))
  rw [representative,quiet_rep A _ quiet,← digit_eq,add_smul,one_smul,mul_smul,
    pow_succ' (Coeff.pi p t) n,mul_smul,← hb,smul_sub]
  abel

end Panel
end QAProbe
#print axioms QAProbe.Panel.omitted_character
#print axioms QAProbe.Panel.reading_at
#print axioms QAProbe.Panel.same_inertia
#print axioms QAProbe.Panel.edge_level
#print axioms QAProbe.Panel.small_at
