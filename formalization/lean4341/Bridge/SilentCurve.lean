import Bridge.RadicalFields
import Bridge.SilentSampling

/-!
# Silent replacement on the elliptic-curve compositum

The finite group is the image of the actual representation and
Kummer vector. Its action on the compositum is identified in
`Kummer.pair_aut`. No disjointness hypothesis is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
open ECPoints.SilentThree
namespace ECPoints.Curve.Record.Kummer
set_option synthInstance.maxSize 4096
open scoped Classical


section Joint

variable {G L A : Type*} [Group G] [Group L] [Group A]
    (r : G →* L) (κ : G →* A)

def lin : (r.prod κ).range →* L :=
  (MonoidHom.fst L A).comp (r.prod κ).range.subtype

def vec : (r.prod κ).range →* A :=
  (MonoidHom.snd L A).comp (r.prod κ).range.subtype

theorem lin_onto (hr : Function.Surjective r) :
    Function.Surjective (lin r κ) := by
  intro m
  obtain ⟨g,hg⟩ := hr m
  exact ⟨(r.prod κ).rangeRestrict g,hg⟩

theorem vec_onto (hκ : Function.Surjective κ) :
    Function.Surjective (vec r κ) := by
  intro a
  obtain ⟨g,hg⟩ := hκ a
  exact ⟨(r.prod κ).rangeRestrict g,hg⟩

theorem lin_ker : (lin r κ).ker.map (vec r κ) = r.ker.map κ := by
  ext a
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨x,rfl⟩ := (r.prod κ).rangeRestrict_surjective g
    exact ⟨x,hg,he⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨(r.prod κ).rangeRestrict g,hg,he⟩

theorem vec_ker : (vec r κ).ker.map (lin r κ) = κ.ker.map r := by
  ext m
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨x,rfl⟩ := (r.prod κ).rangeRestrict_surjective g
    exact ⟨x,hg,he⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨(r.prod κ).rangeRestrict g,hg,he⟩

end Joint

abbrev three : Nat.Primes := ⟨3,by decide⟩
abbrev A3 (k : ℕ) (B : Finset Nat.Primes) := Labels B (3 ^ k)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n k : ℕ)
  (B : Finset Nat.Primes) (hk : k ≤ n+1)

abbrev G3 := (pair E three n k B hk).range

abbrev r3 : G3 E n k B hk →* M :=
  lin (special E three n) (labels three n k hk B)

abbrev v3 : G3 E n k B hk →* A3 k B :=
  vec (special E three n) (labels three n k hk B)

abbrev N3 : Subgroup (A3 k B) :=
  (special E three n).ker.map (labels three n k hk B)

theorem r3_onto (hf : Function.Surjective (residual E three).asGroupHom) :
    Function.Surjective (r3 E n k B hk) :=
  lin_onto _ _ (special_onto E three n le_rfl hf)

theorem v3_onto : Function.Surjective (v3 E n k B hk) :=
  vec_onto _ _ (labels_onto three n k hk B le_rfl)

theorem silent_iff (g : BaseGal three n) :
    SilentThree.Silent (r3 E n k B hk ((pair E three n k B hk).rangeRestrict g)) ↔
      ECPoints.Curve.Silent E three g.val :=
  (residual_silent_iff E three g.val).symm

theorem v3_read (g : BaseGal three n) (i : B) :
    ((v3 E n k B hk ((pair E three n k B hk).rangeRestrict g) i).val : QB) =
      g.val (Mode.root three k i.val) / Mode.root three k i.val := rfl


variable (hf : Function.Surjective (residual E three).asGroupHom)

include hf in
theorem field_choices :
    common E three n k B = cut (level three n) ∨
      (relativeFinrank (common_le E three n k B) = 3 ∧
       ∃ χ : A3 k B →* Multiplicative F, Function.Surjective χ ∧
         χ.comp (labels three n k hk B) = quotient.comp (special E three n) ∧
         N3 E n k B hk = χ.ker) := by
  have hr := special_onto E three n le_rfl hf
  have hv := labels_onto three n k hk B le_rfl
  rcases linear_choices _ (labels three n k hk B) hr with ha|ha
  · obtain ⟨χ,hχ,hcomp,hker⟩ := common_cubic _ _ hr hv ha
    refine Or.inr ⟨?_,χ,hχ,hcomp,hker⟩
    rw [common_degree E three n k B hk le_rfl,show
      (special E three n).ker.map (labels three n k hk B) = _ from hker, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr hχ,Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  · exact Or.inl ((common_eq_iff E three n k B hk le_rfl).mpr (top_iff _ _ hv ha))

def primeLaw : A3 k B → ℚ := law (r3 E n k B hk) (v3 E n k B hk)

include hf in
theorem silent_law :
    primeLaw E n k B hk = blend (N3 E n k B hk) (1/5) := by
  rw [primeLaw,exact_law _ _ (r3_onto E n k B hk hf) (v3_onto E n k B hk)]
  exact congrArg (fun H => blend H (1/5)) (lin_ker _ _)

variable [Fintype (rootsOfUnity (3 ^ k) QB)]

include hf in
theorem silent_draws (l : ℕ) :
    repeated (primeLaw E n k B hk) l = blend (N3 E n k B hk) ((1/5)^(l+1)) := by
  rw [silent_law E n k B hk hf,repeated_blend]

include hf in
theorem silent_disjoint (hd : common E three n k B = cut (level three n)) (l : ℕ) :
    repeated (primeLaw E n k B hk) l = flat (A3 k B) := by
  have htop : N3 E n k B hk = ⊤ := (common_eq_iff E three n k B hk le_rfl).mp hd
  rw [silent_draws E n k B hk hf,htop,blend_top]

include hf in
theorem silent_cubic (hd : common E three n k B ≠ cut (level three n)) (l : ℕ) :
    relativeFinrank (common_le E three n k B) = 3 ∧
    tv (repeated (primeLaw E n k B hk) l) (flat (A3 k B)) = 2 / (3 * 5^(l+1)) := by
  refine ⟨((field_choices E n k B hk hf).resolve_left hd).1,?_⟩
  have hr := r3_onto E n k B hk hf
  have hv := v3_onto E n k B hk
  apply cubic_tv _ _ hr hv _ l
  apply (linear_choices _ _ hr).resolve_right
  intro ht
  apply hd
  apply (common_eq_iff E three n k B hk le_rfl).mpr
  exact (lin_ker _ _).symm.trans (top_iff _ _ hv ht)

include hf in
theorem silent_replacement (f : ℕ → A3 k B → ℚ) (l : ℕ) (e : Equiv.Perm (A3 k B))
    {ε : ℚ} (hε : 0 ≤ ε) (hprob : ∀ i ≤ l, Probability (f i))
    (he : ∀ i ≤ l, tv (f i) (primeLaw E n k B hk) ≤ ε) :
    tv (draws f l ∘ e) (flat (A3 k B)) ≤ 2 / (3 * 5^(l+1)) + 5/4 * ε :=
  replacement _ _ (r3_onto E n k B hk hf) (v3_onto E n k B hk) f l e hε hprob he


include hf in
/-- The exact discrepancy as a function of the common field degree.
Any fixed relabeling, in particular any fixed contribution of outside
factors, preserves the expression. -/
theorem degree_discrepancy (l : ℕ) (e : Equiv.Perm (A3 k B)) :
    tv (repeated (primeLaw E n k B hk) l ∘ e) (flat (A3 k B)) =
      (1/5)^(l+1) * (1 - 1 / relativeFinrank (common_le E three n k B)) := by
  let H := N3 E n k B hk
  have hH : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hA : (0 : ℚ) < Nat.card (A3 k B) := Nat.cast_pos.mpr Nat.card_pos
  have hcard : (H.index : ℚ) * Nat.card H = Nat.card (A3 k B) := by
    exact_mod_cast H.index_mul_card
  have hp : (0 : ℚ) < H.index := pos_of_mul_pos_left (hA.trans_eq hcard.symm) hH.le
  rw [relabel_tv,silent_law E n k B hk hf,repeated_tv _ _ (by norm_num),
    common_degree E three n k B hk le_rfl]
  have he : (Nat.card H : ℚ) / Nat.card (A3 k B) = 1 / H.index := by
    rw [div_eq_div_iff hA.ne' hp.ne',one_mul,mul_comm,hcard]
  rw [show (Nat.card (N3 E n k B hk) : ℚ) / Nat.card (A3 k B) = _ from he]

#print axioms silent_iff
#print axioms v3_read
#print axioms field_choices
#print axioms silent_law
#print axioms silent_draws
#print axioms silent_disjoint
#print axioms silent_cubic
#print axioms silent_replacement
#print axioms degree_discrepancy

end ECPoints.Curve.Record.Kummer
