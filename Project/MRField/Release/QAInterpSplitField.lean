import MRField.Release.QAInterpSplitSite
import MRField.Release.QAInterpOther

/-! The splitting field may be enlarged once, before sampling, to make
the untwisted action trivial on any fixed finite torsion layer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Filter
open scoped Classical Topology
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)

def fixTorsion (N : ℕ) : Subgroup (SAV.GK k) where
  carrier := {g | ∀ x : Geom A, N • x = 0 → (pointAction A k).act g x = x}
  one_mem' x _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb x hx := by rw [map_mul,end_mul,hb x hx,ha x hx]
  inv_mem' {a} ha x hx := by
    calc
      _ = (pointAction A k).act a⁻¹ ((pointAction A k).act a x) := by rw [ha x hx]
      _ = _ := by rw [← end_mul,← map_mul,inv_mul_cancel,map_one]; rfl

omit [NumberField k] in
instance normal_fix (N : ℕ) : (fixTorsion A N).Normal where
  conj_mem a ha b := by
    intro x hx
    have he : N • (pointAction A k).act b⁻¹ x = 0 := by rw [← map_nsmul,hx,map_zero]
    rw [map_mul,map_mul,end_mul,end_mul,ha _ he,← end_mul,← map_mul,mul_inv_cancel,map_one]
    rfl

theorem open_fix {N : ℕ} (pos : 0 < N) :
    IsOpen (fixTorsion A N : Set (SAV.GK k)) := by
  have : Finite (MRField.killed N (Geom A)) :=
    (SAV.PowAPI.finite A (AlgebraicClosure k) pos).to_subtype
  apply (fixTorsion A N).isOpen_of_mem_nhds (g := 1)
  have e : ∀ᶠ g in 𝓝 (1 : SAV.GK k), ∀ x : MRField.killed N (Geom A),
      (pointAction A k).act g x.val = x.val := by
    apply eventually_all.mpr
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      ((pointAction A k).lc x.val) 1] with g hg
    simpa only [map_one,AddMonoid.End.one_apply] using hg
  exact e.mono fun _ h x hx => h ⟨x,hx⟩

variable {L K : IntermediateField ℚ ℂ} [NumberField L] [NumberField K]

def TrivialAt (N : ℕ) (K : IntermediateField ℚ ℂ) :=
  ∀ g : SAV.GK k, Arch.group k g ∈ GKrel (Arch.number k) K → g ∈ fixTorsion A N

theorem extend_split [(GKrel (Arch.number k) L).Normal]
    {N : ℕ} (pos : 0 < N) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ L ≤ K ∧
      (GKrel (Arch.number k) K).Normal ∧ TrivialAt A N K := by
  let T := (fixTorsion A N).comap (Arch.group k).symm.toMonoidHom
  have ho : IsOpen (T : Set (GK (Arch.number k))) :=
    (open_fix A pos).preimage (Arch.continuous_back _)
  obtain ⟨K,hk,hb,eq⟩ := exists_GKrel_eq (GKrel (Arch.number k) L ⊓ T) (isOpen_GKrel.inter ho)
  refine ⟨K,hk,(GKrel_le_iff hb).mp (eq.le.trans inf_le_left),?_,?_⟩
  · rw [eq]
    infer_instance
  intro g hg
  have ht : Arch.group k g ∈ T := (eq.le hg).2
  change (Arch.group k).symm (Arch.group k g) ∈ fixTorsion A N at ht
  rwa [MulEquiv.symm_apply_apply] at ht

theorem setup_split (h : Arch.number k ≤ L) [(GKrel (Arch.number k) L).Normal]
    (p m d : ℕ) [hp : Fact p.Prime] (extra : Finset (Site k)) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (hl : Arch.number k ≤ K)
        (s : Auxiliary.Setup hl (p^(m+1))),
      L ≤ K ∧ extra ⊆ s.S ∧ exceptions A p ⊆ s.S ∧ TrivialAt A (p^d) K := by
  obtain ⟨M,hM,hle,hn,fix⟩ := extend_split A (L := L) (pow_pos hp.out.pos d)
  obtain ⟨K,hK,hl,s,hlt,he,hb⟩ := setup_for_tests A (h.trans hle) p m extra
  exact ⟨K,hK,hl,s,hle.trans hlt,he,hb,fun g hg => fix g (GK_antitone hlt hg)⟩

end QAInterp
#print axioms QAInterp.open_fix
#print axioms QAInterp.extend_split
#print axioms QAInterp.setup_split
