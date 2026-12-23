import MRField.Release.QAInterpIndependence

/-! Normalize inertia separately for every possible option.  Only
the prescribed single-prime factor is used in choosing the power. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local Ray Primes Auxiliary Primes.Cells Finset
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p t m l : ℕ} [hp : Fact p.Prime]

theorem site_marks {w : Site k} (ι : qbar →+* Qpbar w.resPrime.val)
    (above : finPlace (Arch.number k) ι = w)
    (clear : Frobenius.Clear (Arch.number k) w.resPrime) :
    ∃ D : Marks k, D.emb w = ι ∧ DetectsInertia D w := by
  let emb := Function.update (fun w : Site k => pointAt w) w ι
  have all (v : Site k) : finPlace (Arch.number k) (emb v) = v := by
    by_cases h : v = w
    · subst v
      rwa [show emb w = ι from Function.update_self ..]
    rw [show emb v = pointAt v from Function.update_of_ne h ..]
    exact finPlace_pointAt _
  obtain ⟨D,h,det⟩ := marks_exist emb all
  exact ⟨D,by rw [h]; exact Function.update_self ..,det w clear⟩

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (F : r.Panel e.event) {j : Fin l}

def optionChar (z : F.OptionAt j) : Character k := (Arch.idele k).symm (r.each z)

theorem option_read (z : F.OptionAt j) :
    orderOf (reading (F.prime z) (Arch.idele k (optionChar F z))) = p^(m+1) := by
  rw [optionChar,MulEquiv.apply_symm_apply]
  exact (congrArg orderOf (s.s.ok _ (F.outside z) z.val.val.2).2).trans
    (Auxiliary.kind_at (zero_lt_one.trans_le e.scale.lower) z.val.prop.1).2.2.2

theorem option_order (z : F.OptionAt j) : orderOf (optionChar F z) = p^(m+1) := by
  rw [← Arch.order]
  apply Nat.dvd_antisymm
  · rw [optionChar,MulEquiv.apply_symm_apply,orderOf_dvd_iff_pow_eq_one]
    exact F.exponent z
  exact (dvd_of_eq (option_read F z).symm).trans (orderOf_map_dvd _ _)

omit [NumberField k] in
theorem lower_order {χ : Character k} (ht : t ≤ m) (full : orderOf χ = p^(m+1)) :
    orderOf (submark p (m+1) t χ) = p^(t+1) := by
  have e : p^(m+1) = p^(m+1-(t+1)) * p^(t+1) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hd : p^(m+1-(t+1)) ∣ orderOf χ := ⟨_,full.trans e⟩
  rw [submark,orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) hd,full,e,
    Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

theorem option_lower (ht : t ≤ m) (z : F.OptionAt j) :
    orderOf (submark p (m+1) t (optionChar F z)) = p^(t+1) :=
  lower_order ht (option_order F z)

theorem option_read_lower (ht : t ≤ m) (z : F.OptionAt j) :
    orderOf (reading (F.prime z) (Arch.idele k (submark p (m+1) t (optionChar F z)))) =
      p^(t+1) := by
  have e : p^(m+1) = p^(m+1-(t+1)) * p^(t+1) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hd : p^(m+1-(t+1)) ∣
      orderOf (reading (F.prime z) (Arch.idele k (optionChar F z))) :=
    ⟨_,(option_read F z).trans e⟩
  rw [submark,map_pow,map_pow,orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) hd,
    option_read F z,e,Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

def Normalized (ht : t ≤ m) (z : F.OptionAt j) (D : Marks k) :=
  ReadsP p D (F.prime z) ∧
    Character.rotation (option_lower F ht z) (D.τ (F.prime z)) = generator (p^(t+1))

theorem choose_option (ht : t ≤ m) (z : F.OptionAt j)
    (ι : qbar →+* Qpbar (F.prime z).resPrime.val)
    (above : finPlace (Arch.number k) ι = F.prime z) :
    ∃ D : Marks k, D.emb (F.prime z) = ι ∧ Normalized F ht z D := by
  obtain ⟨D,he,hdet⟩ := site_marks ι above ((s.safe _ (F.outside z)).below h)
  have prime : ¬ (F.prime z).resPrime.val ∣ p^(t+1) := fun hu =>
    s.fixed.regular.tame _ (F.outside z) (hu.trans (pow_dvd_pow p (Nat.succ_le_succ ht)))
  obtain ⟨E,hE,read,gen⟩ := normalized_mark hdet prime (option_lower F ht z)
    (option_read_lower F ht z)
  exact ⟨E,(congrFun hE _).trans he,read,gen⟩

theorem site_reading (z : F.Vertex) (j : Fin l) :
    reading (F.prime (z j)) (Arch.idele k (F.χ z)) =
      reading (F.prime (z j)) (Arch.idele k (optionChar F (z j))) := by
  let w := F.prime (z j)
  have hout := F.outside (z j)
  have anchor : reading w (r.anchor F.rest) = 1 := by
    rw [Experiment.Axes.anchor,map_mul,Ray.silent.mpr (mt (@e.fixed.2 _) hout),one_mul,map_prod]
    refine prod_eq_one fun d _ => Ray.silent.mpr fun bad => ?_
    have hh := (s.s.ok _ (F.rest d).prop.2 (F.rest d).val.2).1.2 bad
    exact F.previous (z j) d ((mem_insert.mp hh).resolve_right hout)
  change reading w _ = reading w _
  simp only [Experiment.Axes.Panel.χ,Experiment.character,MulEquiv.apply_symm_apply,
    Experiment.Axes.Panel.put,Experiment.Axes.assembled,map_mul,anchor,one_mul,map_prod,optionChar]
  rw [prod_eq_single j]
  · intro i _ hi
    exact Ray.silent.mpr fun bad => (Cond.mem_ram _ _).mp bad
      (F.unramified (z i) (z j) hi)
  · simp

theorem active_rotation (ht : t ≤ m) (z : F.Vertex) (j : Fin l) (D : Marks k)
    (ok : Normalized F ht (z j) D) :
    Character.rotation (layer_order F j ht z) (D.τ (F.prime (z j))) =
      generator (p^(t+1)) := by
  let w := F.prime (z j)
  have equal : F.χ z (D.τ w) = optionChar F (z j) (D.τ w) := by
    have hu : reading w (Arch.idele k (F.χ z / optionChar F (z j))) = 1 := by
      rw [map_div,map_div,site_reading F z j,div_self']
    have hv := unramified D _ _ (Ray.silent.mp hu)
    rw [Char.div_apply] at hv
    exact (div_eq_one_iff_eq ((optionChar F (z j)).ne_zero _)).mp hv
  exact (signed_eq false (layer_order F j ht z) (option_lower F ht (z j))
    _ equal).trans ok.2

end QAInterp
#print axioms QAInterp.site_marks
#print axioms QAInterp.option_order
#print axioms QAInterp.choose_option
#print axioms QAInterp.active_rotation
