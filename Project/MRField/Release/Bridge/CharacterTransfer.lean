import MRField.Release.Bridge.ScalarTransfer
import Mathlib.GroupTheory.OrderOfElement

/-!
# Normalized transfer of a character

On an element in the kernel, the normalized transfer preserves any
value shared by all conjugates. We use exactly the archive's section,
coset motion and topology on the subgroup.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.Global
open Selmer Selmer.Primitive Selmer.WeilLocal Filter Topology Multiplicative

variable {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group I] {p : ℕ} [Fact p.Prime]

theorem constBase (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    WeilLocal.Base (1 : ℤ) (1 : G →* ℤ) (𝓝) :=
  ⟨mul_nhds,pure_le_nhds,fun _ _ => Eventually.of_forall fun _ => ⟨0,by simp⟩⟩

def CommonValues (D : Subgroup G) (y : D →* Multiplicative (ZMod p))
    (z : G →* Multiplicative (ZMod p)) : Prop :=
  ∀ g ∈ D, ∀ a : Multiplicative (ZMod p),
    (∀ (t : G) (x : D), x.val = t⁻¹ * g * t → y x = a) → z g = a

theorem transfer_char_surj [Finite I] (q : G →* I) (onto : Function.Surjective q)
    (hq : LC₁ (𝓝) q) (hp : ¬p ∣ Nat.card I)
    (y : q.ker →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y) :
    ∃ z : G →* Multiplicative (ZMod p), LC₁ (𝓝) z ∧ CommonValues q.ker y z := by
  let : Fintype I := Fintype.ofFinite _
  let X := cosets q onto
  let cut (g : G) (i : I) : q.ker := ⟨X.cut g i,X.inside g i⟩
  let f (g : G) (i : I) := (y (cut g i)).toAdd
  let n : ZMod p := Fintype.card I
  let t (g : G) := ofAdd (n⁻¹ * ∑ i : I, f g i)
  have tmul (g h : G) : t (g*h) = t g * t h := by
    apply toAdd.injective
    change n⁻¹ * ∑ i : I, f (g*h) i =
      n⁻¹ * ∑ i : I, f g i + n⁻¹ * ∑ i : I, f h i
    have e (i : I) : f (g*h) i = f g (X.move h i) + f h i := by
      unfold f
      rw [show cut (g*h) i = cut g (X.move h i) * cut h i from Subtype.ext (X.cut_mul g h i),
        map_mul]
      rfl
    simp_rw [e]
    rw [Finset.sum_add_distrib,Equiv.sum_comp (X.move h) (f g),mul_add]
  refine ⟨MonoidHom.mk' t tmul,fun g => ?_,fun g hg a ha => ?_⟩
  · have ev : ∀ᶠ x in 𝓝 g, ∀ i : I, f x i = f g i := by
      refine eventually_all.mpr fun i => ?_
      have ct : Tendsto (fun x => cut x i) (𝓝 g) (𝓝 (cut g i)) := by
        rw [show 𝓝 (cut g i) = induced (𝓝) q.ker (cut g i) from nhds_induced _ _]
        exact cut_continuous (constBase G) X (move_lc q onto hq) i g
      exact (ct.eventually (hy (cut g i))).mono fun _ e => congrArg toAdd e
    filter_upwards [ev] with x hx
    change t x = t g
    unfold t
    simp_rw [hx]
  · have ne : n ≠ 0 := fun e => hp (by
      rw [Nat.card_eq_fintype_card]
      exact (ZMod.natCast_eq_zero_iff _ _).mp e)
    have e (i : I) : f g i = a.toAdd := by
      refine congrArg toAdd (ha (X.rep i) (cut g i) ?_)
      change (X.rep (X.move g i))⁻¹ * g * X.rep i = _
      have hm : X.move g i = i := by
        change q g * i = i
        rw [MonoidHom.mem_ker.mp hg,one_mul]
      rw [hm]
    change t g = a
    unfold t
    simp_rw [e]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ ne,ofAdd_toAdd]

theorem transfer_char [Finite I] (q : G →* I)
    (hq : LC₁ (𝓝) q) (hp : ¬p ∣ Nat.card I)
    (y : q.ker →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y) :
    ∃ z : G →* Multiplicative (ZMod p), LC₁ (𝓝) z ∧ CommonValues q.ker y z := by
  have hq' : LC₁ (𝓝) q.rangeRestrict :=
    fun g => (hq g).mono fun _ he => Subtype.ext he
  have tr := transfer_char_surj (p := p) q.rangeRestrict q.rangeRestrict_surjective hq'
    (fun h => hp (h.trans q.range.card_subgroup_dvd_card))
  rw [MonoidHom.ker_rangeRestrict] at tr
  exact tr y hy

end ECPoints.Global

#print axioms ECPoints.Global.transfer_char
