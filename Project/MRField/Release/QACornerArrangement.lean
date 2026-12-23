import MRField.Release.QACornerQuiet
import MRField.Release.QACornerHybridMatch

/-! # A panel's list of places, with only inertia constraints outside -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace QACorner
open Finset MRField MRField.Orbit MRField.Arch
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] {p t : ℕ}
    {ι : Type} [DecidableEq ι] (A : SAV.AbVar K) (z : ι) (J : Finset ι)
    (η : Finset ι → SAV.GK K →* Indices p t) (n : ℕ)
    (S : Set (FinPlace (number K))) (o e : Point)
    (a₀ : Point.group K o) (a₁ : Point.group K e)
local notation "D" => insert z J
local notation "φ" => η D

structure Arrangement : Prop where
  many : J.Nonempty
  out₀ : Point.place K o ∉ S
  out₁ : Point.place K e ∉ S
  anchor : VariesAt z J η o z
  fresh : VariesAt z J η e z
  old_prime : Kummer.Active (r := o.1) A o.2 n (η ∅) (η (insert z J)) a₀
  new_prime : Kummer.Active (r := e.1) A e.2 n (η (insert z J)) (η ∅) a₁
  retained : ∀ v : S, ConstantAt z J η (standard v.val) ∨
    ∃ a ∈ J, Moving A z J η n (standard v.val) a
  outside : ∀ v ∉ S, v ≠ Point.place K o → v ≠ Point.place K e →
    Good.sound A p v.resPrime ∧ Good.Frobenius A p v.resPrime ∧
      UnramifiedAt z J η (standard v)

variable {A z J η n S o e a₀ a₁} (d : Arrangement A z J η n S o e a₀ a₁)

theorem omitted_site {v : FinPlace (number K)} (out : v ∉ S)
    (vo : v ≠ Point.place K o) (ve : v ≠ Point.place K e) :
    ¬ Kummer.Keep S o e (standard v) := by
  rintro (h | h | h)
  · exact out (by rwa [Point.standard_place] at h)
  · exact vo ((Point.standard_place v).symm.trans (congrArg (Point.place K) h))
  · exact ve ((Point.standard_place v).symm.trans (congrArg (Point.place K) h))

variable [Fact p.Prime]

include d in
theorem Arrangement.unknown (i : Point) (hi : i ∈ Point.places K o e)
    (out : ¬ Kummer.Keep S o e i) :
    Good.sound A p i.1 ∧ Good.Frobenius A p i.1 ∧ UnramifiedAt z J η i := by
  rcases hi with h | h | ⟨v,vo,ve,rfl⟩
  · exact (out (.inr (.inl h))).elim
  · exact (out (.inr (.inr h))).elim
  exact d.outside v (fun h => out (.inl (by rwa [Point.standard_place]))) vo ve

include d in
theorem Arrangement.first : Kummer.Outside A φ S o e := by
  intro i hi out
  obtain ⟨ok,fro,off⟩ := d.unknown i hi out
  exact ⟨ok,fro,off D (Subset.refl _)⟩

include d in
theorem Arrangement.second : Kummer.Outside A φ⁻¹ S o e := by
  intro i hi out
  obtain ⟨ok,fro,off⟩ := d.unknown i hi out
  exact ⟨ok,fro,off.inverse D (Subset.refl _)⟩

end QACorner
#print axioms QACorner.omitted_site
#print axioms QACorner.Arrangement.first
#print axioms QACorner.Arrangement.second
