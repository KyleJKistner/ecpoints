import MRField.Release.QACornerProper
import MRField.Release.QACornerScale

/-!
# Residual slopes from the panel edges

The coefficient is calibrated with the quotient of the two signed
characters. Fixed places and one moving direction require just the
same local character identities as the proper membership tests.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace QACorner
open MRField MRField.Orbit Finset
variable {p t : ℕ} [Fact p.Prime]

theorem trivial_coordinate {x : Indices p t} {d : ZMod p} (h : coordinate x d) (e : x = 1) :
    d = 0 := by
  obtain ⟨n,hn,rfl⟩ := h
  have hv := orderOf_dvd_of_pow_eq_one (hn.trans e)
  rw [generator_order] at hv
  exact (ZMod.natCast_eq_zero_iff _ _).mpr
    ((dvd_pow_self p (Nat.succ_ne_zero t)).trans hv)

theorem opposite_coordinates {x y : Indices p t} {c d : ZMod p}
    (hx : coordinate x c) (hy : coordinate y d) (e : x*y = 1) : d = -c := by
  obtain ⟨n,hn,rfl⟩ := hx
  obtain ⟨m,hm,rfl⟩ := hy
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact trivial_coordinate (x := x*y)
    ⟨n+m,(pow_add _ n m).trans (congrArg₂ (· * ·) hn hm),(Nat.cast_add n m).symm⟩ e

namespace PanelData
variable {K : Type} [Field K] {A : SAV.AbVar K}
    {ι U V : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup V] [Module (Coeff.O p t) V]
    {z : ι} {J : Finset ι}
    {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    {F' : Facets (Coeff.pi p t) z J (SAV.GK K) V}
    {q : Readings (Coeff.pi p t) U (Change.D A p t K)}
    {r : Readings (Coeff.pi p t) V (Change.D A p t K)}
    (P : PanelData A F q) (Q : PanelData A F' r)
local notation "D" => insert z J
local notation "s" => residue p t

def Edges : Prop := ∀ g i, i ∈ D →
  coordinate (P.char ∅ g / P.char {i} g) (F.digit s g i)

theorem edges_of_sums (h : ∀ g i, i ∈ D → ∃ n : ℕ,
    generator (p^(t+1)) ^ n = P.char ∅ g / P.char {i} g ∧
      F.a g i = ∑ j ∈ range n, Coeff.z p t ^ j) : P.Edges := by
  intro g i hi
  obtain ⟨n,e,he⟩ := h g i hi
  rw [Facets.digit,he]
  exact coordinate_sum _ _ e

theorem opposite (one : P.Edges) (two : Q.Edges) (dual : ∀ I, Q.char I = (P.char I)⁻¹)
    (g : SAV.GK K) (i : ι) (hi : i ∈ J) :
    F'.digit s g i = -F.digit s g i := by
  apply opposite_coordinates (one g i (mem_insert_of_mem hi)) (two g i (mem_insert_of_mem hi))
  rw [dual,dual]
  simp only [MonoidHom.inv_apply]
  rw [div_mul_div_comm,mul_inv_cancel,mul_inv_cancel,div_one]

theorem zero (edge : P.Edges) (g : SAV.GK K) (i : ι) (hi : i ∈ D)
    (same : P.char ∅ g = P.char {i} g) : F.digit s g i = 0 :=
  trivial_coordinate (edge g i hi) (div_eq_one.mpr same)

theorem stationary {H : Type} (τ : H → SAV.GK K) (edge : P.Edges)
    (many : J.Nonempty)
    (same : ∀ I ⊂ D, ∀ g, P.char I (τ g) = P.char D (τ g)) :
    F.still s τ ∧ ∀ g, F.digit s (τ g) z = 0 := by
  have all (g : H) (i : ι) (hi : i ∈ D) : F.digit s (τ g) i = 0 := by
    have small : ({i} : Finset ι) ⊂ D := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi,?_⟩
      intro e
      have eq := congrArg Finset.card e
      rw [card_singleton,card_insert_of_notMem F.out] at eq
      have pos := Finset.card_pos.mpr many
      omega
    have emp := Finset.ssubset_of_subset_of_ssubset (empty_subset _) small
    exact P.zero edge _ i hi ((same _ emp g).trans (same _ small g).symm)
  exact ⟨fun g i hi => all g i (mem_insert_of_mem hi),fun g => all g z (mem_insert_self _ _)⟩

theorem change_at {H : Type} (τ : H → SAV.GK K) (edge : P.Edges) (a : ι) (ha : a ∈ D)
    {θ : SAV.GK K →* Indices p t}
    (lo : ∀ I ⊂ D, a ∉ I → ∀ g, P.char I (τ g) = θ (τ g)) :
    ∀ g i, i ∈ D → i ≠ a → F.digit s (τ g) i = 0 := by
  intro g i hi ne
  have h : a ∉ ({i} : Finset ι) := fun e => ne (mem_singleton.mp e).symm
  have sub : ({i} : Finset ι) ⊂ D :=
    ⟨singleton_subset_iff.mpr hi,fun e => h (e ha)⟩
  exact P.zero edge _ i hi
    ((lo _ (Finset.ssubset_of_subset_of_ssubset (empty_subset _) sub)
      (notMem_empty _) g).trans (lo _ sub h g).symm)

end PanelData
end QACorner
#print axioms QACorner.trivial_coordinate
#print axioms QACorner.opposite_coordinates
#print axioms QACorner.PanelData.edges_of_sums
#print axioms QACorner.PanelData.opposite
#print axioms QACorner.PanelData.stationary
#print axioms QACorner.PanelData.change_at
