import MRField.FinitePair

/-! # The same finite pairing and the same two reductions at the two candidate orders -/
noncomputable section
set_option autoImplicit false
namespace MRField.FinitePair.Data.Test
open MRChecks Finset MRChecks.Layout MRChecks.Indexing MRChecks.Blocks
open MRChecks.Directions MRChecks.Scored
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] {π : R}
    {D : Data π l k colors L M N} {t : Table k L} {i : Fin colors} {B : Set (Fin k)}
    (G : D.Test t i B p) {J : Finset (Fin k)} (s : Split J)

abbrev plan : Plan p k L where
  V := G.X
  W := G.Y
  J := J
  s := s
  eval := G.eval
  read := G.read

theorem slot (c : Cell s.cells Bool) {H : Finset (Fin k)} (h : H ⊆ s.cells) :
    U (plan G s) t (cut c H) = space G H := by
  rw [on_cut (plan G s) t c (H:=H) h]
  unfold space
  apply congrArg (Submodule.span (ZMod p))
  apply Set.ext
  intro x
  constructor
  · rintro ⟨a,ha,u⟩
    exact ⟨H,rfl,a,ha,u⟩
  · rintro ⟨T,eq,a,ha,u⟩
    obtain rfl := Finset.coe_injective eq
    exact ⟨a,ha,u⟩

theorem same (n : ℕ) (u v : Value (plan G s)) :
    Layout.D (plan G s) u v =
      Bipair.form (common G n) (s.l.length+s.r.length) u v := by
  simp [Layout.D,plan,Bipair.form,common,Split.exponent,zsmul_eq_mul]
  rfl

theorem uniform {I H : Finset (Fin k)} (cells : s.cells = I ∪ H) (dis : Disjoint I H)
    {n r : ℕ} (length : s.l.length+s.r.length = r)
    {u v : G.X × G.Y}
    (a : u ∈ space G (I : Set (Fin k))) (b : v ∈ space G (H : Set (Fin k)))
    (det : Bipair.form (common G n) r u v ≠ 0) :
    wins (plan G s) t := by
  have sub : I ⊆ s.cells := by rw [cells]; exact subset_union_left
  let j : Directions.Part s.cells := ⟨I,mem_powerset.mpr sub⟩
  have rest : s.cells \ j.val = H := by
    change s.cells \ I = H
    rw [cells]
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,disjoint_right.mp dis h⟩⟩
  intro c
  refine ⟨j,u,?_,v,?_,?_⟩
  · rw [Directions.left,slot G s c sub]
    exact a
  · rw [Directions.right,slot G s c sdiff_subset,rest]
    exact b
  · rw [same G s n u v,length]
    exact det

variable {w : Order k} {n d : ℕ} {z a b : Fin k} {Color : Type} {col : Fin k → Color}

theorem build (triangle : Triple col w n z a b) (fit : n+d ≤ k)
    (det : Bipair.detected (common G n) (Blocks.first w n) (Blocks.second w n) d) :
    ∃ q : Split ((initial w (n+d)).erase z), normal q a b ∧ wins (plan G q) t := by
  classical
  obtain ⟨I,hi,H,hh,u,hu,v,hv,x⟩ := det
  let A := I.toFinset
  let C := H.toFinset
  have ei : (A : Set (Fin k)) = I := Set.coe_toFinset I
  have eh : (C : Set (Fin k)) = H := Set.coe_toFinset H
  rw [← ei] at hi hu x
  rw [← eh] at hh hv x
  obtain ⟨q,hq,cells,dis,len⟩ := arrange triangle fit hi hh
  change Bipair.form (common G n) (n-(1+((A : Set (Fin k)) ∪ ↑C).ncard)+d) u v ≠ 0 at x
  rw [← coe_union,Set.ncard_coe_finset] at x
  exact ⟨q,hq,uniform G q cells dis len hu hv x⟩

end MRField.FinitePair.Data.Test
#print axioms MRField.FinitePair.Data.Test.build
