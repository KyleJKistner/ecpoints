import Bridge.SilentThree

/-!
# Exact vector distribution at a silent position for p = 3

Both projections may have a common cubic quotient. Keep the actual
fibre product, including arbitrary multiplicities from the common kernel.
The result is a fixed mixture of the uniforms on the whole vector group
and on a subgroup of index one or three.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open scoped Classical
open Selmer Selmer.GroupLaw
namespace ECPoints.SilentThree

variable {G A : Type*} [Group G] [CommGroup A]
    (r : G →* M) (κ : G →* A)
    (hr : Function.Surjective r) (hκ : Function.Surjective κ)

/-- The vector subgroup attainable while fixing the linear field. -/
abbrev N := r.ker.map κ

include hr in
theorem linear_choices : κ.ker.map r = quotient.ker ∨ κ.ker.map r = ⊤ := by
  apply containing_derived
  intro m hm
  obtain ⟨x,hx,he⟩ := Scalar.lift_derived r hr hm
  exact Subgroup.mem_map.mpr ⟨x,MonoidHom.mem_ker.mpr (Scalar.fixes_abelian hx κ),he⟩

include hκ in
theorem top_iff (hd : κ.ker.map r = ⊤) : N r κ = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨x,hx⟩ := hκ a
  obtain ⟨⟨g,hg,he⟩,_⟩ := (support_coset r κ a (fun _ => True) x hx 1).mpr
    ⟨hd ▸ Subgroup.mem_top _, trivial⟩
  exact Subgroup.mem_map.mpr ⟨g,MonoidHom.mem_ker.mpr he,hg⟩

include hr hκ in
theorem common_cubic (hd : κ.ker.map r = quotient.ker) :
    ∃ χ : A →* Multiplicative F, Function.Surjective χ ∧ χ.comp κ = quotient.comp r ∧
      N r κ = χ.ker := by
  have hker : κ.ker ≤ (quotient.comp r).ker := by
    intro x hx
    have hu : r x ∈ κ.ker.map r := Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
    rw [hd] at hu
    exact hu
  let e := MonoidHom.liftOfSurjective (G₃ := Multiplicative F) κ hκ
  let χ := e ⟨quotient.comp r,hker⟩
  have he : χ.comp κ = quotient.comp r := congrArg Subtype.val
    (e.symm_apply_apply ⟨quotient.comp r,hker⟩)
  have hv (g : G) : χ (κ g) = quotient (r g) := DFunLike.congr_fun he g
  refine ⟨χ,?_,he,?_⟩
  · intro v
    obtain ⟨m,rfl⟩ := quotient_onto v
    obtain ⟨g,rfl⟩ := hr m
    exact ⟨κ g,hv g⟩
  · ext a
    constructor
    · rintro ⟨g,hg,rfl⟩
      rw [MonoidHom.mem_ker,hv,MonoidHom.mem_ker.mp hg,map_one]
    · intro ha
      obtain ⟨x,rfl⟩ := hκ a
      have h : r x ∈ κ.ker.map r := by
        rw [hd,MonoidHom.mem_ker, ← hv]
        exact MonoidHom.mem_ker.mp ha
      obtain ⟨y,hy,hy'⟩ := Subgroup.mem_map.mp h
      exact Subgroup.mem_map.mpr ⟨x*y⁻¹, MonoidHom.mem_ker.mpr
        (by rw [map_mul,map_inv,hy',mul_inv_cancel]),
        by rw [map_mul,map_inv,MonoidHom.mem_ker.mp hy,inv_one,mul_one]⟩

theorem cubic_card {χ : A →* Multiplicative F} (hc : Function.Surjective χ) :
    Nat.card A = 3 * Nat.card χ.ker := by
  have h := χ.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hc, Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,mul_comm] at h
  exact h.symm

include hr hκ in
theorem vector_choices : N r κ = ⊤ ∨ Nat.card A = 3 * Nat.card (N r κ) := by
  rcases linear_choices r κ hr with h|h
  · obtain ⟨χ,hc,_,he⟩ := common_cubic r κ hr hκ h
    rw [he]
    exact Or.inr (cubic_card hc)
  · exact Or.inl (top_iff r κ hκ h)


include hκ in
/-- Silent elements mapping to a prescribed label, counted on the
linear side of the compositum. -/
theorem supported_cubic (hd : κ.ker.map r = quotient.ker) (χ : A →* Multiplicative F)
    (hc : χ.comp κ = quotient.comp r) (a : A) :
    Nat.card (Support r κ a Silent) = if χ a = 1 then 7 else 4 := by
  obtain ⟨x,rfl⟩ := hκ a
  rw [← coset_silent]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [support_coset r κ _ _ x rfl, hd, MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one, show χ (κ x) = _ from DFunLike.congr_fun hc x]
  exact and_congr_left fun _ => eq_comm

include hκ in
theorem supported_full (hd : κ.ker.map r = ⊤) (a : A) :
    Nat.card (Support r κ a Silent) = 15 := by
  obtain ⟨x,hx⟩ := hκ a
  rw [← silent_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [support_coset r κ _ _ x hx, hd, and_iff_right (Subgroup.mem_top _)]

theorem kernel_count :
    Nat.card r.ker = Nat.card (N r κ) * Nat.card (Kernel r κ) := by
  let W : A → Prop := fun _ => True
  have hs : Nat.card (Support κ r 1 W) = Nat.card (N r κ) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro a
    rw [support_coset κ r 1 W 1 (map_one _), map_one, inv_one,one_mul,
      and_iff_left (show W a from trivial)]
  have hk : Nat.card (Kernel κ r) = Nat.card (Kernel r κ) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))
  have he : Nat.card (Sample κ r 1 W) = Nat.card r.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_iff_left trivial))
  rw [← he, ← Nat.card_congr (GroupLaw.product κ r 1 W),Nat.card_prod,hk,hs]

include hr in
theorem total_count :
    Nat.card {g : G // Silent (r g)} = 15 * Nat.card r.ker := by
  let f : G →* M := 1
  have h (g : G) : f g = 1 := rfl
  have he : Nat.card (Sample r f 1 Silent) = Nat.card {g : G // Silent (r g)} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => and_iff_right (h g)))
  have hk : Nat.card (Kernel r f) = Nat.card r.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => and_iff_right (h g)))
  have hs : Nat.card (Support r f 1 Silent) = 15 := by
    rw [← silent_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro m
    obtain ⟨g,hg⟩ := hr m
    exact and_iff_right ⟨g,h g,hg⟩
  rw [← he, ← Nat.card_congr (GroupLaw.product r f 1 Silent),Nat.card_prod,hk,hs]

def law (a : A) : ℚ :=
  (Nat.card (Sample r κ a Silent) : ℚ) / Nat.card {g : G // Silent (r g)}

include hr in
theorem law_ratio [Finite G] (a : A) :
    law r κ a = (Nat.card (Support r κ a Silent) : ℚ) / (15 * Nat.card (N r κ)) := by
  have hn : (Nat.card (Kernel r κ) : ℚ) ≠ 0 := by
    let _ : Nonempty (Kernel r κ) := ⟨⟨1,map_one _,map_one _⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [law,← Nat.card_congr (GroupLaw.product r κ a Silent),Nat.card_prod,total_count r hr,
    kernel_count r κ,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul, ← mul_assoc,
    mul_div_mul_right _ _ hn]
  norm_num


variable {A' : Type*} [Group A']

def flat (A : Type*) (_ : A) : ℚ := 1 / Nat.card A

def onSubgroup (H : Subgroup A') (x : A') : ℚ :=
  if x ∈ H then 1 / (Nat.card H : ℚ) else 0

/-- (1−t) times uniform on A plus t times uniform on H. -/
def blend (H : Subgroup A') (t : ℚ) (x : A') :=
  (1-t) * flat A' x + t * onSubgroup H x

theorem blend_top (t : ℚ) : blend (⊤ : Subgroup A') t = flat A' := by
  funext x
  rw [blend,onSubgroup,ite_eq_left (Subgroup.mem_top _),Subgroup.card_top,flat]
  ring

include hr hκ in
theorem exact_law [Finite G] :
    law r κ = blend (N r κ) (1/5) := by
  have _ := Finite.of_surjective _ hκ
  rcases linear_choices r κ hr with h|h
  · obtain ⟨χ,hc,hf,he⟩ := common_cubic r κ hr hκ h
    funext a
    rw [law_ratio r κ hr,supported_cubic r κ hκ h χ hf,he,blend,flat,onSubgroup,
      cubic_card hc, MonoidHom.mem_ker,Nat.cast_mul]
    have hp : (Nat.card χ.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    by_cases hz : χ a = 1
    · rw [ite_eq_left hz,ite_eq_left hz]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right hz,ite_eq_right hz]
      push_cast
      field_simp
      ring
  · have he := top_iff r κ hκ h
    rw [he,blend_top]
    funext a
    rw [law_ratio r κ hr,supported_full r κ hκ h,he,Subgroup.card_top,flat]
    push_cast
    ring

end ECPoints.SilentThree
#print axioms ECPoints.SilentThree.common_cubic
#print axioms ECPoints.SilentThree.vector_choices
#print axioms ECPoints.SilentThree.supported_cubic
#print axioms ECPoints.SilentThree.total_count
#print axioms ECPoints.SilentThree.exact_law
