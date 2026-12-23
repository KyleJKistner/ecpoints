import MRField.Release.QAInterpWorkingLattice

/-! Characterwise point representatives in the chosen stable lattice.
No list or vertex options enter the choice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9000
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV MRChecks.Power
open scoped Classical
namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M : ℕ} [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
    (side : Bool) (χ : Character k)
local notation "π" => Coeff.pi p t

def Valid (m : ℕ) (side : Bool) (χ : Character k) (x : GK k → L.space) : Prop :=
  ∃ o : orderOf (submark p (m+1) t χ) = p^(t+1),
    P.FromPoints (signed side χ o) (signed_lc side χ o) (fun g => (x g).val) ∧
    L.digits.value 1 ∘ x ∉ (L.action (signed side χ o) (signed_lc side χ o)).boundaries ∧
    ∃ i ≤ L.loss, LatticeDigits.Reduces L.digits
      (L.action (signed side χ o) (signed_lc side χ o)) (L.scaled (P.value m side χ)) x i

theorem valid_exists (h : P.Active m side χ) : ∃ x, L.Valid m side χ x := by
  obtain ⟨o,hx,ne,_⟩ := P.valid side χ h
  obtain ⟨i,z,le,r,nz⟩ := LatticeDigits.primitive _ _ (L.commutes _ _)
    L.complete L.surjective (L.retained _ _ ne)
  exact ⟨z,o,L.reduced_point _ _ (L.scaled_point _ _ hx) r,nz,i,le,r⟩

def value (m : ℕ) (side : Bool) (χ : Character k) : GK k → L.space :=
  if h : P.Active m side χ then (L.valid_exists side χ h).choose else 0

theorem valid (h : P.Active m side χ) : L.Valid m side χ (L.value m side χ) := by
  rw [value,dite_eq_left h]
  exact (L.valid_exists side χ h).choose_spec

theorem primitive (h : P.Active m side χ) (u : L.space) :
    ∃ o : orderOf (submark p (m+1) t χ) = p^(t+1),
      ∃ g, π • L.value m side χ g - scalar p t (signed side χ o g)⁻¹ • L.rep g u + u ∉
        multiples π 2 ↥L.space := by
  obtain ⟨o,_,ne,_⟩ := L.valid side χ h
  exact ⟨o,LatticeDigits.adjusted _ _ _ ne u
    (fun g y => scalar p t (signed side χ o g)⁻¹ • L.rep g y)
    (fun g => L.at_twist _ _ g 2 u)⟩

variable (F : Grid k p m t l M) (u v : Fin l → Fin M)
    {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p t)
    (I : Set (GK k)) (τ : Fin l → Fin M → GK k)

def values (S : Finset (Fin l)) := L.value m side (F.χ (vertex u v S))

def tests : Submodule (Coeff.O p t) (GK k → ↥L.space) :=
  (P.localTests places ψ).comap (L.space.subtype.compLeft (GK k))

theorem good (S : Finset (Fin l)) (h : P.Active m side (F.χ (vertex u v S)))
    (hl : LocalData A F u v side places ψ I τ S) :
    Good (T := ↥L.space) F u v (actSign p t side) L.rep (L.tests places ψ) I τ
      (L.values side F u v) S := by
  obtain ⟨o,hx,_,_⟩ := L.valid side _ h
  exact ⟨fun g a => Subtype.ext (hx.cross g a),hx.local_mem places ψ hl.1,
    fun g hg => Subtype.ext (hx.quiet g (hl.2.1 g hg).1 (hl.2.1 g hg).2),
    fun i j hij => Subtype.ext (hx.quiet _ (hl.2.2 i j hij).1 (hl.2.2 i j hij).2)⟩

theorem shifted_primitive (S : Finset (Fin l)) (h : P.Active m side (F.χ (vertex u v S)))
    (c : L.space) : ∃ g, shifted F u v (actSign p t side) L.rep
      (L.values side F u v) c S g ∉ multiples π 2 ↥L.space := by
  obtain ⟨o,g,hg⟩ := L.primitive side _ h c
  exact ⟨g,hg⟩

end Working
end QAInterp
#print axioms QAInterp.Working.valid_exists
#print axioms QAInterp.Working.valid
#print axioms QAInterp.Working.primitive
#print axioms QAInterp.Working.good
#print axioms QAInterp.Working.shifted_primitive
