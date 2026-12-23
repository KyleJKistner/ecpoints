import MRField.CrossedPool
import MRField.PadComparison
import OAI.NumberTheory.Transcendence.Arith.Relative

/-! # An open subgroup simultaneously fixing the coefficient group -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRField.Ambient
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local Filter
open scoped Classical
variable {k M : Type} [Field k] [NumberField k] [AddCommGroup M]
  {L : IntermediateField ℚ ℂ} [NumberField L] (h : Arch.number k ≤ L)
  (ρ : DiscreteAction (SAV.GK k) M) (B : AddSubgroup M)

def embedGal : GK L →* SAV.GK k :=
  (Arch.group k).symm.toMonoidHom.comp (Subgroup.inclusion (GK_antitone h))

omit [NumberField L] in
theorem embed_continuous : Continuous (embedGal h) :=
  (Arch.continuous_back k).comp (continuous_subtype_val.subtype_mk _)

omit [NumberField L] in
theorem embed_range : (embedGal h).range = (GKrel (Arch.number k) L).comap
    (Arch.group k).toMonoidHom := by
  ext g
  change (∃ t, embedGal h t = g) ↔ (Arch.group k g).val ∈ GK L
  constructor
  · rintro ⟨t,rfl⟩
    unfold embedGal
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
    exact t.prop
  intro hg
  exact ⟨⟨_,hg⟩,(Arch.group k).symm_apply_apply g⟩

instance embed_finite : Finite (SAV.GK k ⧸ (embedGal h).range) := by
  apply Subgroup.quotient_finite_of_isOpen
  rw [embed_range]
  exact isOpen_GKrel.preimage (Arch.continuous_group k)

def fixesAll : Subgroup (SAV.GK k) where
  carrier := {g | ∀ x ∈ B, ρ.act g x = x}
  one_mem' x _ := by rw [map_one]; rfl
  mul_mem' hg ht x hx := by rw [map_mul,end_mul,ht _ hx,hg _ hx]
  inv_mem' {g} hg x hx := by
    calc
      _ = ρ.act g⁻¹ (ρ.act g x) := congrArg _ (hg x hx).symm
      _ = x := by rw [← end_mul,← map_mul,inv_mul_cancel,map_one]; rfl

omit [NumberField k] in
theorem fixes_open [Finite B] : IsOpen (fixesAll ρ B : Set (SAV.GK k)) := by
  have he : (fixesAll ρ B : Set (SAV.GK k)) =
      ⋂ x : B, {g | ρ.act g x.val = x.val} := by
    ext g
    rw [Set.mem_iInter]
    exact ⟨fun h x => h _ x.prop,fun h x hx => h ⟨x,hx⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun x => ρ.lc x.val {x.val}

theorem split_exists [Finite B] :
    ∃ L : IntermediateField ℚ ℂ, ∃ _ : NumberField L, ∃ h : Arch.number k ≤ L,
      Ray.splitting ρ B (embedGal h) := by
  obtain ⟨E,hE,he,eq⟩ := exists_GKrel_eq
    ((fixesAll ρ B).comap (Arch.group k).symm.toMonoidHom)
    ((fixes_open ρ B).preimage (Arch.continuous_back k))
  refine ⟨E,hE,he,embed_continuous he,fun t => ?_⟩
  have ht : Subgroup.inclusion (GK_antitone he) t ∈ GKrel (Arch.number k) E := t.prop
  rw [eq] at ht
  exact ht

theorem inertia_embeds (v : FinPlace L) {g : GK L} (hg : g ∈ Arith.inertiaGroup v) :
    embedGal h g ∈ inertiaRegion (pointAt v) k := by
  obtain ⟨x,hx,rfl⟩ := hg
  have hm := (mem_localGal L _).mp x.prop
  let y : localGal (Arch.number k) (pointAt v) :=
    ⟨x.val,(mem_localGal _ _).mpr (GK_antitone h hm)⟩
  exact ⟨_,⟨y,hx,rfl⟩,rfl⟩

end MRField.Ambient
#print axioms MRField.Ambient.split_exists
#print axioms MRField.Ambient.inertia_embeds
