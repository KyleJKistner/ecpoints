import MRChecks.Cycles
import Mathlib.Data.Set.Card

/-!
# The one-step gain and lifting from the last block

Write C for the negative of the off-diagonal entry, and u,w for
the actions of the uniformizer. The argument works for finite additive
groups. Equality of the two kernel orders forces every compatible last
coordinate to lift, by descending through powers of the nilpotent w.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Neighbor

variable {A D : Type} [AddCommGroup A] [AddCommGroup D]
    (a : A →+ A) (d : D →+ D) (c : D →+ A)

def admissible : Set D := {y | d y = 0 ∧ ∃ x, a x = c y}

abbrev Kernel := {z : A × D // d z.2 = 0 ∧ a z.1 = c z.2}

def last : Kernel a d c → d.ker := fun z => ⟨z.val.2,z.property.1⟩

theorem onto : Function.Surjective (last a d c) ↔
    ∀ y, d y = 0 → y ∈ admissible a d c := by
  constructor
  · intro h y hy
    obtain ⟨⟨⟨x,z⟩,_,hz⟩,he⟩ := h ⟨y,hy⟩
    have : z = y := congrArg Subtype.val he
    subst z
    exact ⟨hy,x,hz⟩
  · rintro h ⟨y,hy⟩
    obtain ⟨x,hx⟩ := (h y hy).2
    exact ⟨⟨(x,y),hy,hx⟩,rfl⟩

theorem order : Nat.card (Kernel a d c) = (admissible a d c).ncard * Nat.card a.ker := by
  choose v hv using fun y : admissible a d c => y.property.2
  let f : admissible a d c × a.ker → Kernel a d c :=
    fun z => ⟨(v z.1 + z.2.val,z.1.val),z.1.property.1,by
      rw [map_add,hv,AddMonoidHom.mem_ker.mp z.2.property,add_zero]⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩ he
      have h : (v x + i.val,x.val) = (v y + j.val,y.val) := congrArg Subtype.val he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      have : x = y := Subtype.ext h₂
      subst y
      exact Prod.ext rfl (Subtype.ext (add_left_cancel h₁))
    · rintro ⟨⟨x,y⟩,hy,hx⟩
      change a x = c y at hx
      let z : admissible a d c := ⟨y,hy,x,hx⟩
      have ker : x - v z ∈ a.ker := by
        rw [AddMonoidHom.mem_ker,map_sub,hv,hx]
        exact sub_self _
      exact ⟨(z,⟨_,ker⟩),Subtype.ext (Prod.ext (add_sub_cancel _ _) rfl)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_coe_set_eq]

variable (u : A →+ A) (w : D →+ D)
    (ua : ∀ x, a (u x) = u (a x))
    (wd : ∀ y, d (w y) = w (d y))
    (wc : ∀ y, c (w y) = u (c y))
    (nil : ∃ n : ℕ, ∀ y, w^[n] y = 0)

include ua in
theorem bigger : admissible a d c ⊆ admissible a d (u.comp c) := by
  rintro y ⟨hy,x,hx⟩
  exact ⟨hy,u x,(ua x).trans (congrArg u hx)⟩

include ua in
theorem monotone [Finite D] : Nat.card (Kernel a d c) ≤ Nat.card (Kernel a d (u.comp c)) := by
  rw [order,order]
  exact Nat.mul_le_mul_right _ (Set.ncard_le_ncard (bigger a d c u ua))

include wd wc nil in
theorem descend (h : admissible a d (u.comp c) ⊆ admissible a d c) :
    Function.Surjective (last a d c) := by
  rw [onto]
  obtain ⟨n,hn⟩ := nil
  have down (j : ℕ) (y : D) (hy : d y = 0) (hz : w^[j] y = 0) :
      y ∈ admissible a d c := by
    induction j generalizing y with
    | zero =>
      have : y = 0 := hz
      exact ⟨hy,0,by rw [this,map_zero,map_zero]⟩
    | succ j ih =>
      have hw : d (w y) = 0 := by rw [wd,hy,map_zero]
      obtain ⟨x,hx⟩ := (ih (w y) hw hz).2
      exact h ⟨hy,x,hx.trans (wc y)⟩
  exact fun y hy => down n y hy (hn y)

include ua wd wc nil in
theorem equal [Finite A] [Finite D] :
    Nat.card (Kernel a d (u.comp c)) = Nat.card (Kernel a d c) ↔
    Function.Surjective (last a d c) := by
  rw [order,order]
  constructor
  · intro h
    have he := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := a.ker)) h
    have eq := Set.eq_of_subset_of_ncard_le (bigger a d c u ua) he.le
    exact descend a d c u w wd wc nil eq.ge
  · intro h
    have eq : admissible a d c = admissible a d (u.comp c) :=
      Set.Subset.antisymm (bigger a d c u ua) (fun y hy => (onto a d c).mp h y hy.1)
    rw [eq]

include ua wd wc nil in
/-- The two identifications are the coordinate decompositions of the
full kernel and its quotient block in the same scalar permutation basis.
The commutation hypothesis identifies coordinatewise projection. -/
theorem local_test [Finite A] [Finite D] {V W : Type} {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (γ : V → V) (δ : W → W) (q : V → W) (e : ∀ x, q (γ x) = δ (q x))
    (big : Kernel a d c ≃ (Fin t → Cycles.Row γ hk))
    (small : d.ker ≃ (Fin t → Cycles.Row δ hk))
    (square : ∀ z i, small (last a d c z) i = Cycles.project γ δ q e hk (big z i)) :
    Nat.card (Kernel a d (u.comp c)) = Nat.card (Kernel a d c) ↔
      Function.Surjective (Cycles.reduce γ δ q e k) := by
  rw [equal a d c u w ua wd wc nil,← Cycles.lift γ δ q e hk ht]
  constructor
  · intro h y
    obtain ⟨z,hz⟩ := h (small.symm y)
    refine ⟨big z,?_⟩
    funext i
    exact (square z i).symm.trans (congrFun ((congrArg small hz).trans
      (small.apply_symm_apply _)) i)
  · intro h y
    obtain ⟨x,hx⟩ := h (small y)
    refine ⟨big.symm x,small.injective ?_⟩
    funext i
    rw [square,big.apply_symm_apply]
    exact congrFun hx i

end MRChecks.Neighbor
#print axioms MRChecks.Neighbor.equal
#print axioms MRChecks.Neighbor.local_test
