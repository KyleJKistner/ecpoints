import MRField.FaceReadings
import MRChecks.Stable

/-! # Stability from complete boxes in the support of the paired records -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1070000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N G : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {π : R}

variable [Mul G] (ρ : G → Module.End R M) (σ : G → Module.End R N)
    {B : Set (Fin k)} {t : Table k L} {c : Fin colors}

def Equation (π : R) (l : ℕ) (H : Finset (Fin k)) (x : G → Finset (Fin k) → M) :=
  MRChecks.Stable.Identity π ρ (fun _ : Unit => H) (fun _ => x) (l+1)

theorem inside_span {H : Finset (Fin k)} {x : G → Finset (Fin k) → M}
    (eq : Equation ρ π l H x) {P : Submodule R M}
    (floor : multiples π (l+1) M ≤ P) (inner : ∀ I ⊆ H, ∀ g, x g I ∈ P)
    {h : G} {a : M} (hx : x h H - a ∈ multiples π (l+1) M) (g : G) : ρ g a ∈ P := by
  let U := fun _ : Unit => H
  let F := fun _ : Unit => x
  let Z := MRChecks.Stable.lattice π U F (l+1)
  have sub : Z ≤ P := by
    refine sup_le (span_le.mpr ?_) floor
    rintro w ⟨_,r,I,hi,rfl⟩
    exact inner I hi r
  have mem : x h H ∈ Z := (le_sup_left : span R (Stable.values U F) ≤ Z)
    (subset_span ⟨(),h,H,Finset.Subset.refl H,rfl⟩)
  have lo : multiples π (l+1) M ≤ Z := le_sup_right
  have ha : a ∈ Z := by simpa using Z.sub_mem mem (lo hx)
  exact sub (Stable.invariant π ρ U F (l+1) eq g a ha)

theorem stable_side (E : Side π l k colors L M) (t : Table k L) (c : Fin colors)
    (B : Set (Fin k))
    (lift : ∀ (H : Finset (Fin k)), ↑H ⊆ B → ∀ v ∈ t H, ∀ a ∈ E.read c H v,
      ∃ (x : G → Finset (Fin k) → M) (h : G), Equation ρ π l H x ∧
        (∀ I ⊆ H, ∀ g, x g I ∈ lattice E t c B) ∧ x h H - a ∈ multiples π (l+1) M)
    (g : G) : ∀ u ∈ lattice E t c B, ρ g u ∈ lattice E t c B := by
  let P := lattice E t c B
  have lo : multiples π (l+1) M ≤ P := le_sup_right
  suffices P ≤ P.comap (ρ g) from fun _ hu => this hu
  refine sup_le (span_le.mpr ?_) ?_
  · rintro a ⟨H,sub,v,hv,ha⟩
    obtain ⟨x,h,eq,inner,hx⟩ := lift H sub v hv a ha
    exact inside_span ρ eq lo inner hx g
  rintro a ⟨w,rfl⟩
  exact lo ⟨_,map_smul (ρ g) _ _⟩

namespace Data
variable {D : Data π l k colors L M N}

def Covered (D : Data π l k colors L M N) (t : Table k L) (c : Fin colors)
    (B : Set (Fin k)) : Prop :=
  ∀ H : Finset (Fin k), ↑H ⊆ B → ∀ v ∈ t H,
    ∃ (x : G → Finset (Fin k) → M) (y : G → Finset (Fin k) → N),
      Equation ρ π l H x ∧ Equation σ π l H y ∧
      D.pairs c H v = decode (encode π l (fun g => x g H) (fun g => y g H)) ∧
      ∀ I ⊆ H, ∃ w ∈ t I,
        D.pairs c I w = decode (encode π l (fun g => x g I) (fun g => y g I))

theorem stable (cover : Covered ρ σ D t c B) (g : G) :
    (∀ a ∈ D.P t c B, ρ g a ∈ D.P t c B) ∧
    (∀ b ∈ D.Q t c B, σ g b ∈ D.Q t c B) := by
  constructor
  · refine stable_side ρ D.left t c B ?_ g
    intro H sub v hv a ha
    obtain ⟨x,y,eq,_,top,lower⟩ := cover H sub v hv
    obtain ⟨⟨a,b⟩,h,rfl⟩ := ha
    rw [top] at h
    obtain ⟨u,hu,_⟩ := read_back h
    refine ⟨x,u,eq,?_,hu⟩
    intro I hi r
    obtain ⟨w,hw,e⟩ := lower I hi
    exact (D.member t c B (Set.Subset.trans (Finset.coe_subset.mpr hi) sub) hw
      (e.symm ▸ present π l (fun g => x g I) (fun g => y g I) r)).1
  refine stable_side σ D.right t c B ?_ g
  intro H sub v hv b hb
  obtain ⟨x,y,_,eq,top,lower⟩ := cover H sub v hv
  obtain ⟨⟨a,b⟩,h,rfl⟩ := hb
  rw [top] at h
  obtain ⟨u,_,hu⟩ := read_back h
  refine ⟨y,u,eq,?_,hu⟩
  intro I hi r
  obtain ⟨w,hw,e⟩ := lower I hi
  exact (D.member t c B (Set.Subset.trans (Finset.coe_subset.mpr hi) sub) hw
    (e.symm ▸ present π l (fun g => x g I) (fun g => y g I) r)).2

end Data
end MRField.FinitePair
#print axioms MRField.FinitePair.Data.stable
