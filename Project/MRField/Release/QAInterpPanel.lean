import MRField.Release.QAInterpActual

/-! Class field theory at the fixed and moving places of a sampled panel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}
abbrev Site (k : Type) [Field k] [NumberField k] := FinPlace (Arch.number k)

/-- Prolongations can be chosen separately for each prime. -/
structure Marks (k : Type) [Field k] [NumberField k] where
  emb : ∀ w : Site k, qbar →+* Qpbar w.resPrime.val
  above : ∀ w, finPlace (Arch.number k) (emb w) = w
  τ : Site k → SAV.GK k
  inside : ∀ w, Arch.group k (τ w) ∈ inertiaAt (Arch.number k) (emb w)

variable (D : Marks k)

def dec (w : Site k) : Set (SAV.GK k) :=
  {g | Arch.group k g ∈ decompAt (Arch.number k) (D.emb w)}

theorem unramified (χ : Character k) (w : Site k)
    (h : w ∉ Cond.ram (Arch.idele k χ)) : χ (D.τ w) = 1 := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  rw [Cond.mem_ram,not_not] at h
  have hh := h
  rw [← D.above w] at hh
  have hu := (Match.unramified_iff (D.emb w) (GalChar.match_hecke (Arch.marks k χ))).mp hh
  obtain ⟨g,hg,e⟩ := D.inside w
  have hχ := hu g hg
  rw [e] at hχ
  change χ ((Arch.group k).symm (Arch.group k (D.τ w))) = 1 at hχ
  rwa [MulEquiv.symm_apply_apply] at hχ

theorem agree (χ χ' : Character k) (w : Site k)
    (h : (Arch.idele k χ).component w.place = (Arch.idele k χ').component w.place)
    (g : SAV.GK k) (hg : g ∈ dec D w) : χ g = χ' g := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have h1 : (Arch.idele k (χ / χ')).component (finPlace (Arch.number k) (D.emb w)).place = 1 := by
    rw [D.above,map_div,Hecke.component_div,h,div_self']
  obtain ⟨u,hu⟩ := hg
  have hm : Match (Arch.marks k (χ / χ')) (Arch.idele k (χ / χ')) := GalChar.match_hecke _
  obtain ⟨x,hx⟩ := (hm.localInfo (D.emb w)).decomposition.le ⟨u,rfl⟩
  change (Arch.idele k (χ / χ')).component (finPlace (Arch.number k) (D.emb w)).place x =
    (Arch.marks k (χ / χ')) (resK _ _ u) at hx
  rw [h1,hu] at hx
  change (1 : qbar) = (χ / χ') ((Arch.group k).symm (Arch.group k g)) at hx
  rw [MulEquiv.symm_apply_apply,Char.div_apply] at hx
  exact (div_eq_one_iff_eq (χ'.ne_zero g)).mp hx.symm

omit [NumberField k] in
theorem signed_eq (b : Bool) {χ χ' : Character k}
    (h : orderOf (submark p (m+1) t χ) = p^(t+1))
    (h' : orderOf (submark p (m+1) t χ') = p^(t+1)) (g : SAV.GK k)
    (e : χ g = χ' g) : signed b χ h g = signed b χ' h' g := by
  apply congrArg (orientation p t b)
  apply Subtype.ext
  apply Units.ext
  simp only [Character.rotation_val,submark,Char.pow_apply,e]

omit [NumberField k] in
theorem signed_one (b : Bool) {χ : Character k}
    (h : orderOf (submark p (m+1) t χ) = p^(t+1)) (g : SAV.GK k)
    (e : χ g = 1) : signed b χ h g = 1 := by
  have eq : Character.rotation h g = 1 := by
    apply Subtype.ext
    apply Units.ext
    simp only [Character.rotation_val,submark,Char.pow_apply,e,one_pow]
    rfl
  exact (congrArg (orientation p t b) eq).trans (map_one _)

open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

def fixed : Set (Site k) := {w | w ∈ s.S ∨ ∃ j, r.old F.rest j = w}

def support (w : ↥(fixed F)) := dec D w.val

def awayTests : Set (SAV.GK k) := D.τ '' (fixed F)ᶜ

theorem fixed_eq (z z' : F.Vertex) (w : ↥(fixed F)) (g : SAV.GK k) (hg : g ∈ support D F w) :
    F.χ z g = F.χ z' g := by
  apply agree D _ _ w.val _ g hg
  have hn : 1 < p^(m+1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)
  obtain ⟨w,hw⟩ := w
  rcases hw with hw | ⟨j,rfl⟩
  · exact F.on_reserve hn z z' _ (Ray.in_region.mpr hw)
  exact F.frozen hn z z' j

theorem outside_ram (z : F.Vertex) (w : Site k) (hw : w ∉ fixed F)
    (hz : ∀ j, F.prime (z j) ≠ w) : w ∉ Cond.ram (Arch.idele k (F.χ z)) := by
  have hs : w ∉ s.S := fun h => hw (.inl h)
  apply Ray.silent.mp
  simp only [Experiment.Axes.Panel.χ,Experiment.character,MulEquiv.apply_symm_apply,
    Experiment.Axes.Panel.put,Experiment.Axes.assembled,Experiment.Axes.anchor,map_mul,map_prod]
  rw [Ray.silent.mpr (mt (@e.fixed.2 _) hs),one_mul]
  refine Eq.trans ?_ (one_mul (1 : CFT.Char w.place.subgroup))
  apply congrArg₂ (· * ·)
  · apply prod_eq_one
    intro j _
    apply Ray.silent.mpr
    intro h
    have hh := (s.s.ok _ (F.rest j).prop.2 (F.rest j).val.2).1.2 h
    exact hw (.inr ⟨j,((mem_insert.mp hh).resolve_right hs).symm⟩)
  apply prod_eq_one
  intro j _
  exact Ray.silent.mpr fun h => (Cond.mem_ram _ _).mp h
    (Auxiliary.elsewhere (s := s) _ (F.outside (z j)) hs (hz j))

theorem prime_out {j : Fin l} (y : F.OptionAt j) : F.prime y ∉ fixed F := by
  rintro (h | ⟨u,hu⟩)
  · exact F.outside y h
  exact F.previous y u hu.symm


/-- Even a vertex outside the rank event has the required order. -/
theorem full_read (j : Fin l) (z : F.Vertex) :
    orderOf (reading (F.prime (z j)) (Arch.idele k (F.χ z))) = p^(m+1) := by
  let w := F.prime (z j)
  have hout := F.outside (z j)
  have anchor : reading w (r.anchor F.rest) = 1 := by
    rw [Experiment.Axes.anchor,map_mul,Ray.silent.mpr (mt (@e.fixed.2 _) hout),one_mul,map_prod]
    refine prod_eq_one fun d _ => Ray.silent.mpr fun bad => ?_
    have hh := (s.s.ok _ (F.rest d).prop.2 (F.rest d).val.2).1.2 bad
    exact F.previous (z j) d ((mem_insert.mp hh).resolve_right hout)
  have eq : reading w (Arch.idele k (F.χ z)) = reading w (r.each (z j)) := by
    simp only [Experiment.Axes.Panel.χ,Experiment.character,MulEquiv.apply_symm_apply,
      Experiment.Axes.Panel.put,Experiment.Axes.assembled,map_mul,anchor,one_mul,map_prod]
    rw [prod_eq_single j]
    · intro i _ hi
      exact Ray.silent.mpr fun bad => (Cond.mem_ram _ _).mp bad
        (F.unramified (z i) (z j) hi)
    · simp
  have ord : orderOf (reading w (Arch.idele k (F.χ z))) = p^(m+1) := by
    rw [eq]
    exact (congrArg orderOf (s.s.ok _ hout (z j).val.val.2).2).trans
      (Auxiliary.kind_at (zero_lt_one.trans_le e.scale.lower) (z j).val.prop.1).2.2.2
  exact ord

theorem full_order (j : Fin l) (z : F.Vertex) : orderOf (F.χ z) = p^(m+1) := by
  rw [← Arch.order]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    simp only [Experiment.Axes.Panel.χ,Experiment.character,MulEquiv.apply_symm_apply,
      Experiment.assembled,product_assemble,mul_pow,e.fixed.1,one_mul,← prod_pow]
    exact prod_eq_one fun d _ => (s.s.ok _ (F.put z d).prop.2 (F.put z d).val.2).1.1
  exact dvd_trans (dvd_of_eq (full_read F j z).symm)
    (orderOf_map_dvd (reading (F.prime (z j))) (Arch.idele k (F.χ z)))

theorem layer_order (j : Fin l) (ht : t ≤ m) (z : F.Vertex) :
    orderOf (submark p (m+1) t (F.χ z)) = p^(t+1) := by
  have he : p^(m+1) = p^(m+1-(t+1)) * p^(t+1) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hd : p^(m+1-(t+1)) ∣ orderOf (F.χ z) :=
    ⟨p^(t+1),(full_order F j z).trans he⟩
  rw [submark,orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) hd,full_order F j z,he,
    Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

def matrixGrid (j : Fin l) (ht : t ≤ m) (Y : F.Matrix M) : Grid k p m t l M where
  χ w := F.χ (F.corner Y w)
  factors i a := r.each (Y i a)
  order w := layer_order F j ht _
  change w w' := by
    simp only [map_div,Experiment.Axes.Panel.χ,Experiment.character,MulEquiv.apply_symm_apply,
      Experiment.Axes.Panel.put]
    exact r.quotient _ _ _

end QAInterp
#print axioms QAInterp.agree
#print axioms QAInterp.unramified
#print axioms QAInterp.fixed_eq
#print axioms QAInterp.outside_ram
#print axioms QAInterp.full_order
#print axioms QAInterp.matrixGrid
