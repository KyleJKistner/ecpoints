import MRChecks.Indexing
import MRChecks.ReadStep

/-! # Finitely many coordinate splits and fresh frames at both orders -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.FinitePair
open MRChecks MRChecks.Directions MRChecks.Blocks MRChecks.Indexing MRChecks.Tags
open MRChecks.ReadStep MRChecks.Relabel Finset
open scoped Classical
variable {k n d : ℕ}

abbrev Short (k : ℕ) := {l : List (Fin k) // l.Nodup}

theorem short_bound (l : Short k) : l.val.length ≤ k := by
  rw [← List.toFinset_card_of_nodup l.prop]
  simpa using (card_le_univ l.val.toFinset)

theorem short_finite (k : ℕ) : Finite (Short k) := by
  let f : Short k → Fin (k+1) × (Fin k → Option (Fin k)) :=
    fun l => (⟨l.val.length,Nat.lt_succ_of_le (short_bound l)⟩,fun i => l.val[i.val]?)
  apply Finite.of_injective f
  intro l r h
  have len : l.val.length = r.val.length := congrArg (fun x => x.1.val) h
  apply Subtype.ext
  apply List.ext_getElem len
  intro i hl hr
  have e : l.val[i]? = r.val[i]? :=
    congrFun (congrArg Prod.snd h) ⟨i,hl.trans_le (short_bound l)⟩
  rw [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr] at e
  exact Option.some.inj e

theorem splits_finite (J : Finset (Fin k)) : Finite (Split J) := by
  have := short_finite k
  let f : Split J → Short k × Short k := fun x => (⟨x.l,x.hl⟩,⟨x.r,x.hr⟩)
  apply Finite.of_injective f
  rintro ⟨l,r,hl,hr,nl,nr,al,ar,dis⟩ ⟨l',r',hl',hr',nl',nr',al',ar',dis'⟩ e
  have el : l = l' := congrArg (fun a => a.1.val) e
  have er : r = r' := congrArg (fun a => a.2.val) e
  subst l' r'
  rfl

abbrev DirectionsAt (k : ℕ) := Σ D : Finset (Fin k), Σ z : Fin k, Fin k × Split (D.erase z)

theorem choices_finite (k : ℕ) : Finite (DirectionsAt k) := by
  have : ∀ J : Finset (Fin k), Finite (Split J) := splits_finite
  unfold DirectionsAt
  infer_instance

theorem frame_at {x : Vertex (Fin k)} {U : Finset (Tag (Fin k))}
    (off : ∀ i, (i,x i) ∉ U) (w : Order k) (fit : n+2 ≤ k)
    (hd : d ≤ 1) {z : Fin k} (hz : z ∈ rest w n) :
    ∃ R : Frame U x (initial w (n+d)), R.z = z ∧ (w R.o).val = n+d := by
  have room : n+d < k := by omega
  let o := w.symm ⟨n+d,room⟩
  have ho : (w o).val = n+d := by simp [o]
  have inside : z ∈ initial w (n+d) :=
    mem_filter.mpr ⟨mem_univ _,hz.2.trans_le (Nat.le_add_right _ _)⟩
  have outside : o ∉ initial w (n+d) :=
    fun h => (lt_irrefl _ : ¬ n+d < n+d) (ho ▸ (mem_filter.mp h).2)
  have fresh : ∀ i, ∃ y, (i,y) ∉ U ∧ x i ≠ y := by
    intro i
    obtain ⟨⟨j,y⟩,e,free⟩ := Relabel.fresh i (insert (i,x i) U)
    change j = i at e
    subst j
    exact ⟨y,fun h => free (mem_insert_of_mem h),fun h => free (by rw [h];simp)⟩
  choose a ha diff using fresh
  exact ⟨⟨z,o,inside,outside,a,off,ha,diff⟩,rfl,ho⟩

end MRField.FinitePair
#print axioms MRField.FinitePair.choices_finite
#print axioms MRField.FinitePair.frame_at
