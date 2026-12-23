import MRField.Release.QACornerLocalChar

/-! # Comparing with a missing endpoint using proper colors

At a prime of either option in direction a, the factor for direction j
is compared on a face supported on {a,j}. Choosing that option in both
test rows also handles the case where it is absent from the endpoint.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
namespace QACorner.Rows
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (Y : F.Matrix M) (u v : Fin l → Fin M)
  (z : Fin l) (I : Finset (Fin l)) (ht : t ≤ m)
local notation "D" => insert z I
local notation "B" => matrixGrid F z ht Y
local notation "η" => atVertex B u v false
local notation "G" => SAV.GK k
local notation "K₀" => Arch.number k
local notation "R" => row F Y u v

structure Colors : Prop where
  size : 2 < #(insert z I)
  same : ∀ H ⊂ insert z I, ∀ S ⊆ H, ∀ T ⊆ H, F.color (R S) = F.color (R T)

variable {F Y u v z I} (colors : Colors F Y u v z I)

include colors in
theorem factor_eq {S T W : Finset (Fin l)} (hS : S ⊆ D) (hT : T ⊆ D)
    (hW : W ⊆ D) (a : Fin l) (eq : R S a = R T a) (j : Fin l) :
    (r.each (R S j)).component (F.prime (R W a)).place =
    (r.each (R T j)).component (F.prime (R W a)).place := by
  by_cases ha : j = a
  · rw [ha,eq]
  let H : Finset (Fin l) := D ∩ {a,j}
  have low : H ⊂ D := by
    refine ⟨inter_subset_left,fun h => ?_⟩
    have he : #D ≤ #({a,j} : Finset (Fin l)) := card_le_card (h.trans inter_subset_right)
    exact (not_le_of_gt colors.size) (he.trans (by simpa using card_insert_le a ({j} : Finset (Fin l))))
  let L := fun P : Finset (Fin l) => (W ∩ {a}) ∪ (P ∩ {j})
  have small (P) (hP : P ⊆ D) : L P ⊆ H := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact mem_inter.mpr ⟨hW (mem_inter.mp h).1,mem_insert.mpr (.inl (mem_singleton.mp (mem_inter.mp h).2))⟩
    exact mem_inter.mpr ⟨hP (mem_inter.mp h).1,mem_insert_of_mem (mem_inter.mp h).2⟩
  have atA (P) : R (L P) a = R W a := by
    simp [row,Experiment.Axes.Panel.corner,vertex,L,Ne.symm ha]
  have atJ (P) : R (L P) j = R P j := by
    simp [row,Experiment.Axes.Panel.corner,vertex,L,ha]
  have h := F.component ((atA S).trans (atA T).symm)
    (colors.same H low _ (small S hS) _ (small T hT)) j
  rwa [atJ,atJ,atA] at h

include colors in
theorem local_eq {S T W : Finset (Fin l)} (hS : S ⊆ D) (hT : T ⊆ D)
    (hW : W ⊆ D) (a : Fin l) (eq : R S a = R T a) (q : Point)
    (atPlace : Point.place k q = F.prime (R W a)) (g : Point.group k q) :
    η S (Point.map k q g) = η T (Point.map k q g) := by
  apply signed_eq
  apply match_at
  rw [atPlace]
  change (Arch.idele k (F.χ (R S))).component _ = (Arch.idele k (F.χ (R T))).component _
  simp only [Experiment.Axes.Panel.χ,Experiment.character,MulEquiv.apply_symm_apply,
    Experiment.Axes.Panel.put,r.assembled,Hecke.component_mul]
  congr 1
  change Hecke.componentHom (F.prime (R W a)).place _ = Hecke.componentHom (F.prime (R W a)).place _
  rw [map_prod,map_prod]
  exact prod_congr rfl fun j _ => factor_eq colors hS hT hW a eq j

include colors in
theorem varies {W : Finset (Fin l)} (hW : W ⊆ D) (a : Fin l) (ha : a ∈ D)
    (q : Point) (atPlace : Point.place k q = F.prime (R W a)) :
    VariesAt z I η q a := by
  constructor
  · intro S hS hn
    exact local_eq ht colors hS.1 (empty_subset _) hW a
      (by simp [row,Experiment.Axes.Panel.corner,vertex,hn]) q atPlace
  intro S hS hy
  exact local_eq ht colors hS.1 (Subset.refl _) hW a
    (by simp [row,Experiment.Axes.Panel.corner,vertex,ha,hy]) q atPlace

include colors in
theorem unchanged (a : Fin l) (ha : a ∉ D) (q : Point)
    (atPlace : Point.place k q = F.prime (R ∅ a)) : ConstantAt z I η q := by
  intro S hS
  have hn : a ∉ S := fun h => ha (hS.1 h)
  exact local_eq ht colors hS.1 (Subset.refl _) (empty_subset _) a
    (by simp [row,Experiment.Axes.Panel.corner,vertex,hn,ha]) q atPlace

end QACorner.Rows
#print axioms QACorner.Rows.factor_eq
#print axioms QACorner.Rows.local_eq
#print axioms QACorner.Rows.varies
#print axioms QACorner.Rows.unchanged
