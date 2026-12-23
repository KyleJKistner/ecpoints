import MRField.MarkChange
import MRField.Depth

/-! # Ramification detected by the Hecke support, at every marking -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local

variable (χ : Character k) (v : Marked)
theorem unramified_at :
    site k v ∉ Cond.ram (Arch.idele k χ) ↔ quietAt k v ≤ χ.ker := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  rw [Cond.mem_ram,not_not]
  change (Arch.marks k χ).hecke.Unramified (finPlace (Arch.number k) v.2) ↔ _
  rw [Match.unramified_iff v.2 (GalChar.match_hecke _)]
  constructor
  · rintro h _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact h g hg
  exact fun h g hg => h (show Ambient.over v.2 k g ∈ quietAt k v from ⟨_,⟨g,hg,rfl⟩,rfl⟩)

theorem site_prime (k : Type) [Field k] [NumberField k] : (site k v).resPrime = v.1 :=
  Subtype.ext (resPrime_finPlace (Arch.number k) v.2)

def placeMark (w : FinPlace (Arch.number k)) : Marked :=
  ⟨w.resPrime,pointAt w⟩

theorem site_mark (w : FinPlace (Arch.number k)) : site k (placeMark w) = w :=
  finPlace_pointAt w

omit hp in
theorem transport_suitable {u w : Marked} (he : site k u = site k w)
    (h : suitable A φ u) : suitable A φ w := by
  have ht : u.1 = w.1 := (site_prime (k := k) u).symm.trans
    ((congrArg FinPlace.resPrime he).trans (site_prime (k := k) w))
  refine ⟨ht ▸ h.1,fun hw => h.2 ?_⟩
  obtain ⟨σ,hσ⟩ := conjugator u w he
  intro g hg
  have h' := MonoidHom.mem_ker.mp (hw (hσ _ hg))
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one, mul_eq_left] at h'
  exact h'

omit hp in
theorem layer_site {m : ℕ} (h : orderOf (submark p m a χ) = p^(a+1))
    (hs : suitable A (Character.rotation h) v) : site k v ∈ Cond.ram (Arch.idele k χ) := by
  by_contra hv
  refine hs.2 ?_
  rw [Character.rotation_ker]
  intro g hg
  rw [Char.mem_ker,submark,Char.pow_apply,show χ g = 1 from (unramified_at χ v).mp hv hg,one_pow]

omit hp in
theorem inv_suitable : suitable A φ⁻¹ v ↔ suitable A φ v := by
  have h : (φ⁻¹).ker = φ.ker := by ext g; simp [MonoidHom.mem_ker]
  unfold suitable
  rw [h]

end MRField.Ambient
#print axioms MRField.Ambient.unramified_at
#print axioms MRField.Ambient.layer_site
