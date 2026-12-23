import MRField.Release.QAInterpPoints

/-! Characterwise choice of the full trace Kummer representatives on either
side of the matched pair. Neither choice uses the alternatives or marks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QAInterp
open MRField MRField.Orbit SAV MRChecks.Power MRChecks.Interpolation Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p t m l M d n : ℕ} [hp : Fact p.Prime]

def orientation (p t : ℕ) (b : Bool) : Indices p t →* Indices p t :=
  if b then invMonoidHom else MonoidHom.id _

def signed (b : Bool) (χ : Character k)
    (h : orderOf (submark p (m+1) t χ) = p^(t+1)) :=
  (orientation p t b).comp (Character.rotation h)

omit [NumberField k] hp in
theorem signed_lc (b : Bool) (χ : Character k)
    (h : orderOf (submark p (m+1) t χ) = p^(t+1)) :
    IsLocallyConstant (signed b χ h) :=
  (Character.locally_constant h).comp (orientation p t b)

omit [NumberField k] in
theorem witness (b : Bool) (χ : Character k) (h : atLayer A p t (m+1) χ) :
    Realized A p t (signed b χ h.choose) (signed_lc b χ h.choose) := by
  cases b
  · exact h.choose_spec.1
  exact h.choose_spec.2

def point (p t m : ℕ) [Fact p.Prime] (b : Bool) (χ : Character k) :
    GK k → Trace A p t :=
  if h : atLayer A p t (m+1) χ then kummer A (witness A b χ h).choose else 0

omit [NumberField k] in
theorem primitive (b : Bool) (χ : Character k) (h : atLayer A p t (m+1) χ) :
    point A p t m b χ ∉ multiples (Coeff.pi p t) 1 (GK k → Trace A p t) := by
  rw [point,dite_eq_left h]
  exact kummer_nonzero A _ (witness A b χ h).choose_spec

def actSign (p t : ℕ) (b : Bool) : Indices p t →* Indices p t :=
  invMonoidHom.comp (orientation p t b)

abbrev actionOn (p t : ℕ) [Fact p.Prime] := rep (pointAction A k) p t

abbrev Palette (p t : ℕ) [Fact p.Prime] (n l d : ℕ) :=
  Color (Coeff.pi p t) n l d (Trace A p t)

theorem palette_finite (p t : ℕ) [Fact p.Prime] (n l d : ℕ) :
    Finite (Palette A p t n l d) := by
  have := finite_one A p t
  exact finite_color (Coeff.pi p t) n l d

variable (F : Grid k p m t l M) (u v : Fin l → Fin M) (b : Bool)
    {V : Type} (places : V → Set (GK k)) (ψ : V → GK k → Indices p t)
    (I : Set (GK k)) (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)

def values (S : Finset (Fin l)) := point A p t m b (F.χ (vertex u v S))

def atVertex (S : Finset (Fin l)) :=
  signed b (F.χ (vertex u v S)) (F.order (vertex u v S))

/-- Only local Galois data. The first clause asks for agreement on the
fixed support. The others concern inertia outside that support. -/
def LocalData (S : Finset (Fin l)) :=
  (∀ i, ∀ g ∈ places i, atVertex F u v b S g = ψ i g) ∧
  (∀ g ∈ away I τ, Quiet A p g ∧ atVertex F u v b S g = 1) ∧
  (∀ i j, vertex u v S i ≠ j → Quiet A p (τ i j) ∧ atVertex F u v b S (τ i j) = 1)

theorem actual_good (S : Finset (Fin l))
    (h : atLayer A p t (m+1) (F.χ (vertex u v S)))
    (hl : LocalData A F u v b places ψ I τ S) :
    Good F u v (actSign p t b) (actionOn A p t) (conditions A places ψ) I τ
      (values A F u v b) S := by
  have he : values A F u v b S = kummer A (witness A b _ h).choose := by
    unfold values point
    rw [dite_eq_left h]
  unfold Good
  rw [he]
  exact ⟨kummer_cross A _,common_local A _ places ψ hl.1,
    fun g hg => inertia A _ g (hl.2.1 g hg).1 (hl.2.1 g hg).2,
    fun i j hij => inertia A _ _ (hl.2.2 i j hij).1 (hl.2.2 i j hij).2⟩

def pool := QAInterp.residual (Coeff.pi p t) (actionOn A p t) (conditions A places ψ) I

theorem actual_corner (z : Fin l) (J : Finset (Fin l)) (out : z ∉ J)
    (detect : Detects (Coeff.pi p t) (actionOn A p t) (conditions A places ψ) I list)
    (prec : #(insert z J) ≤ n)
    (hc : ∀ H ⊂ insert z J, Mono (Coeff.pi p t) τ list u v H (values A F u v b) n)
    (hit : ∀ S ⊂ insert z J, atLayer A p t (m+1) (F.χ (vertex u v S)))
    (hl : ∀ S ⊂ insert z J, LocalData A F u v b places ψ I τ S) (c : Trace A p t) :
    ∃ raw : GK k → Finset (Fin l) → Trace A p t,
      (∀ g, raw g (insert z J) = 0) ∧
      (∀ g, ∀ H ⊂ insert z J, eval (Coeff.pi p t) (raw g) H =
        shifted F u v (actSign p t b) (actionOn A p t) (values A F u v b) c H g) ∧
      ∀ g h, ∀ H ⊂ insert z J,
        MRChecks.Action.factor (Coeff.pi p t) (slope F u v (actSign p t b) g) H (z::J.toList) •
          base F u v (actSign p t b) (actionOn A p t) ∅ g (eval (Coeff.pi p t) (raw h) H) -
          eval (Coeff.pi p t) (raw (g*h)) H + eval (Coeff.pi p t) (raw g) H ∈
          multiples (Coeff.pi p t) (#J+2) (Trace A p t) :=
  corner F u v _ _ (conditions A places ψ) I τ list (values A F u v b)
    z J out (regular_tate _ _ _) detect prec hc
    (fun S hs => actual_good A F u v b places ψ I τ S (hit S hs) (hl S hs)) c

end QAInterp
#print axioms QAInterp.primitive
#print axioms QAInterp.palette_finite
#print axioms QAInterp.actual_good
#print axioms QAInterp.actual_corner
