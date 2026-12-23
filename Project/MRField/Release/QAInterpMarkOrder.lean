import MRField.Release.QAInterpDetection

/-! The order of the value at a detecting inertia element is precisely
the order of the chosen character on local units. Normalize by a power
prime to p, preserving detection on the residual module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local Ray
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p n t m : ℕ}
  {w : Site k} {D : Marks k} {χ : Character k}

theorem mark_mem (D : Marks k) (w : Site k) :
    D.τ w ∈ Ambient.inertiaRegion (D.emb w) k :=
  ⟨_,D.inside w,(Arch.group k).symm_apply_apply _⟩

def ReadsP (p : ℕ) (D : Marks k) (w : Site k) :=
  ∀ H : Subgroup (SAV.GK k), IsOpen (H : Set (SAV.GK k)) →
    (∀ g ∈ Ambient.inertiaRegion (D.emb w) k, g ^ p ∈ H) →
    D.τ w ∈ H → Ambient.inertiaRegion (D.emb w) k ≤ H

theorem reads_of_detect (det : DetectsInertia D w) (prime : ¬w.resPrime.val ∣ p) :
    ReadsP p D w := fun H ho => det H ho p prime

theorem detect_order (det : DetectsInertia D w)
    (prime : ¬w.resPrime.val ∣ n) (hn : χ ^ n = 1) (a : ℕ) :
    χ (D.τ w) ^ a = 1 ↔ reading w (Arch.idele k χ) ^ a = 1 := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  rw [← Char.pow_apply,← map_pow,← map_pow]
  refine ⟨fun h => ?_,fun h => unramified D _ _ (silent.mp h)⟩
  have kill (g : SAV.GK k) (_ : g ∈ Ambient.inertiaRegion (D.emb w) k) :
      g ^ n ∈ (χ ^ a).ker := by
    rw [Char.mem_ker,Char.pow_apply,map_pow,← Char.pow_apply,hn]
    exact one_pow _
  have all := det _ (χ^a).isOpen_ker n prime kill h
  apply silent.mpr
  rw [Cond.mem_ram,not_not,← D.above w]
  apply (Match.unramified_iff (D.emb w) (GalChar.match_hecke (Arch.marks k (χ ^ a)))).mpr
  intro g hg
  exact all ⟨_,⟨g,hg,rfl⟩,rfl⟩

theorem mark_order (det : DetectsInertia D w)
    (prime : ¬w.resPrime.val ∣ n) (hn : orderOf χ = n)
    (full : orderOf (reading w (Arch.idele k χ)) = n) :
    orderOf (Character.rotation hn (D.τ w)) = n := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr
      (Subtype.ext ((mem_rootsOfUnity ..).mp (Character.rotation hn (D.τ w)).prop))
  apply dvd_trans (dvd_of_eq full.symm)
  rw [orderOf_dvd_iff_pow_eq_one]
  apply (detect_order det prime (show χ ^ n = 1 from hn ▸ pow_orderOf_eq_one χ) _).mp
  have h := congrArg (fun x : Circle n => (x.val : qbar)) (pow_orderOf_eq_one
    (Character.rotation hn (D.τ w)))
  simp only [Subgroup.coe_pow,Units.val_pow_eq_pow_val,Character.rotation_val] at h
  exact h

variable [hp : Fact p.Prime]

omit [NumberField k] in
theorem primitive_power {x : Indices p t} (hx : orderOf x = p^(t+1)) :
    ∃ a : ℕ, a.Coprime p ∧ x ^ a = generator (p^(t+1)) := by
  have top : Subgroup.zpowers x = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,hx]
    exact (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm
  have mem : generator (p^(t+1)) ∈ Submonoid.powers x := by
    rw [mem_powers_iff_mem_zpowers,top]
    exact Subgroup.mem_top _
  obtain ⟨a,ha⟩ := (Submonoid.mem_powers_iff ..).mp mem
  refine ⟨a,((hp.out.coprime_iff_not_dvd).mpr ?_).symm,ha⟩
  rintro ⟨b,hb⟩
  have hd : orderOf (generator (p^(t+1))) ∣ p^t := by
    rw [orderOf_dvd_iff_pow_eq_one,← ha,← pow_mul,← orderOf_dvd_iff_pow_eq_one,
      hx,hb,pow_succ' p t,mul_assoc,mul_comm b]
    rw [← mul_assoc]
    exact dvd_mul_right _ _
  rw [generator_order] at hd
  exact (not_le.mpr (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self t)))
    (Nat.le_of_dvd (pow_pos hp.out.pos _) hd)

def raised (D : Marks k) (w : Site k) (a : ℕ) : Marks k where
  emb := D.emb
  above := D.above
  τ v := if v = w then D.τ v ^ a else D.τ v
  inside v := by
    split
    · rw [map_pow]
      exact Subgroup.pow_mem _ (D.inside v) _
    exact D.inside v

omit hp in
theorem raised_at (D : Marks k) (w : Site k) (a : ℕ) : (raised D w a).τ w = D.τ w ^ a :=
  ite_eq_left rfl

omit hp in
theorem reads_raised (read : ReadsP p D w) {a : ℕ} (cop : a.Coprime p) :
    ReadsP p (raised D w a) w := by
  intro H ho hall hm
  rw [raised_at] at hm
  exact read H ho hall (mem_of_powers cop hm (hall _ (mark_mem D w)))

theorem normalized_mark (det : DetectsInertia D w)
    (prime : ¬w.resPrime.val ∣ p^(t+1)) (hn : orderOf χ = p^(t+1))
    (full : orderOf (reading w (Arch.idele k χ)) = p^(t+1)) :
    ∃ E : Marks k, E.emb = D.emb ∧ ReadsP p E w ∧
      Character.rotation hn (E.τ w) = generator (p^(t+1)) := by
  obtain ⟨a,ha,h⟩ := primitive_power (mark_order det prime hn full)
  have read := reads_of_detect det (p := p) (fun h => prime (dvd_trans h
    (dvd_pow_self p (Nat.succ_ne_zero t))))
  exact ⟨raised D w a,rfl,reads_raised read ha,by rw [raised_at,map_pow,h]⟩

end QAInterp
#print axioms QAInterp.detect_order
#print axioms QAInterp.mark_order
#print axioms QAInterp.primitive_power
#print axioms QAInterp.normalized_mark
