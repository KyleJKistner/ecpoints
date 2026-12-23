import MRField.Release.QACornerAxis

/-!
# The local input to the punctured panel

These are conditions on the characters, selected primes and a finite
torsion field. There is no cochain, cup or lift in the prime data.
The character at the empty vertex can represent option zero locally
even when other directions are set to one.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200
namespace QACorner
open Finset MRField MRField.Orbit MRField.Arch
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] {p t : ℕ}
    {ι : Type} [DecidableEq ι] (A : SAV.AbVar K) (z : ι) (J : Finset ι)
    (η : Finset ι → SAV.GK K →* Indices p t)
local notation "D" => insert z J
local notation "φ" => η D
local notation "θ" => η ∅

def ConstantAt (i : Point) :=
  ∀ I ⊂ D, ∀ g, η I (Point.map K i g) = (φ) (Point.map K i g)

structure VariesAt (i : Point) (a : ι) : Prop where
  lo : ∀ I ⊂ insert z J, a ∉ I → ∀ g, η I (Point.map K i g) = η ∅ (Point.map K i g)
  hi : ∀ I ⊂ insert z J, a ∈ I → ∀ g, η I (Point.map K i g) = η (insert z J) (Point.map K i g)

variable {z J η} {i : Point} {a : ι}
theorem ConstantAt.inverse (h : ConstantAt z J η i) : ConstantAt z J η⁻¹ i :=
  fun I hi g => congrArg Inv.inv (h I hi g)

theorem VariesAt.inverse (h : VariesAt z J η i a) : VariesAt z J η⁻¹ i a :=
  ⟨fun I hi ha g => congrArg Inv.inv (h.lo I hi ha g),
    fun I hi ha g => congrArg Inv.inv (h.hi I hi ha g)⟩

variable (z J η) (n : ℕ)

def Moving (i : Point) (a : ι) := VariesAt z J η i a ∧
  ∃ g : Point.group K i,
    Kummer.Active (r := i.1) A i.2 n θ φ g ∨ Kummer.Active (r := i.1) A i.2 n φ θ g

def Passive (i : Point) := ConstantAt z J η i ∧ Good.sound A p i.1 ∧
  ∀ g : Point.group K i, g.val ∈ inertia i.1.val → (φ) (Point.map K i g) = 1

structure Layout (S : Set (FinPlace (number K))) (o e : Point)
    (a₀ : Point.group K o) (a₁ : Point.group K e) : Prop where
  many : J.Nonempty
  out₀ : Point.place K o ∉ S
  out₁ : Point.place K e ∉ S
  anchor : VariesAt z J η o z
  fresh : VariesAt z J η e z
  old_prime : Kummer.Active (r := o.1) A o.2 n (η ∅) (η (insert z J)) a₀
  new_prime : Kummer.Active (r := e.1) A e.2 n (η (insert z J)) (η ∅) a₁
  retained : ∀ v : S, ConstantAt z J η (standard v.val) ∨
    ∃ a ∈ J, Moving A z J η n (standard v.val) a
  outside : ∀ v ∉ S, v ≠ Point.place K o → v ≠ Point.place K e → Passive A z J η (standard v)

end QACorner
#print axioms QACorner.ConstantAt.inverse
#print axioms QACorner.VariesAt.inverse
