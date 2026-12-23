import MRField.FibreShifts

/-! A permutation representation on attained cochain triples.
No equivariance assumption on the bilinear pairing is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace QAProbe
open MRChecks MRChecks.Fresh MRChecks.Cochains MRChecks.Directions MRChecks.Layout
open Filter
open scoped Classical

section
variable {G V : Type} [Group G] (f : G → V)
    (stable : ∀ g u v, f u = f v → f (g*u) = f (g*v))

def moveState (g : G) (x : Set.range f) : Set.range f :=
  Set.rangeFactorization f (g * x.prop.choose)

include stable in
theorem move_eval (g u : G) :
    moveState f g (Set.rangeFactorization f u) = Set.rangeFactorization f (g*u) :=
  Subtype.ext (stable _ _ _ (Set.rangeFactorization f u).prop.choose_spec)

def permRep : G →* Equiv.Perm (Set.range f) where
  toFun g := {
    toFun := moveState f g
    invFun := moveState f g⁻¹
    left_inv := by
      intro x
      obtain ⟨u,rfl⟩ := Set.rangeFactorization_surjective x
      rw [move_eval f stable,move_eval f stable,inv_mul_cancel_left]
    right_inv := by
      intro x
      obtain ⟨u,rfl⟩ := Set.rangeFactorization_surjective x
      rw [move_eval f stable,move_eval f stable,mul_inv_cancel_left] }
  map_one' := by
    apply Equiv.ext
    intro x
    obtain ⟨u,rfl⟩ := Set.rangeFactorization_surjective x
    exact (move_eval f stable _ _).trans (by rw [one_mul]; rfl)
  map_mul' g h := by
    apply Equiv.ext
    intro x
    obtain ⟨u,rfl⟩ := Set.rangeFactorization_surjective x
    change moveState f (g*h) _ = moveState f g (moveState f h _)
    rw [move_eval f stable,move_eval f stable,move_eval f stable,mul_assoc]

theorem perm_eval (g u : G) :
    permRep f stable g (Set.rangeFactorization f u) = Set.rangeFactorization f (g*u) :=
  move_eval f stable _ _

theorem perm_lc [TopologicalSpace G] [ContinuousMul G] [Finite (Set.range f)]
    (hf : IsLocallyConstant f) : IsLocallyConstant (permRep f stable) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have aux (u : Set.range f) : ∀ᶠ h in nhds g,
      permRep f stable h u = permRep f stable g u := by
    obtain ⟨x,rfl⟩ := Set.rangeFactorization_surjective u
    have ht := hf.comp_continuous (continuous_id.mul (continuous_const (y := x)))
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ht g] with h he
    rw [perm_eval,perm_eval]
    exact Subtype.ext he
  filter_upwards [eventually_all.mpr aux] with h hh
  exact Equiv.ext hh

theorem perm_fixed (g : G) (h : ∀ u, f (u⁻¹*g*u) = f 1) :
    permRep f stable g = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨u,rfl⟩ := Set.rangeFactorization_surjective x
  rw [perm_eval]
  have he := stable u _ _ (h u)
  rw [← mul_assoc, mul_inv_cancel_left, mul_one] at he
  exact Subtype.ext he

end

variable {G : Type} [Group G] {l p : ℕ} [Fact p.Prime] {Λ : Type}
  {P : Plan p l Λ}

abbrev Rows (P : Plan p l Λ) := Cell P.s.pads Bool
abbrev Cols (P : Plan p l Λ) := Cell P.s.cells Bool
abbrev Boxes (P : Plan p l Λ) := Rows P × Cols P

/-- The global input before choosing any test quotient or Frobenius lifts. -/
structure Archive (P : Plan p l Λ) (G : Type) [Group G] where
  coeff : G → Layout.Vector P
  τ : Rows P → Fin l → G
  sheets : Rows P → Cols P → Sheet G P.J (β P)
  old : ∀ a c, Old P.s coeff τ a c (sheets a c)

namespace Archive
variable (T : Archive P G)

abbrev sheet (d : Boxes P) := T.sheets d.1 d.2

def state (d : Boxes P) (g : G) :=
  ((T.sheet d).x g, (T.sheet d).y g, (T.sheet d).b g)

theorem stable (d : Boxes P) (g u v : G) (he : T.state d u = T.state d v) :
    T.state d (g*u) = T.state d (g*v) := by
  obtain ⟨hx,hy,hb⟩ := (show (T.sheet d).x u = (T.sheet d).x v ∧
      (T.sheet d).y u = (T.sheet d).y v ∧ (T.sheet d).b u = (T.sheet d).b v by
    simpa only [state,Prod.mk.injEq] using he)
  have ox : Crossed (T.sheet d).x := ((T.old d.1 d.2).lawX d.1).crossed
  have oy : Crossed (T.sheet d).y := ((T.old d.1 d.2).lawY d.1).crossed
  have h₁ := (T.sheet d).hb g u
  have h₂ := (T.sheet d).hb g v
  unfold d1 cup at h₁ h₂
  rw [hy,hb] at h₁
  have eq := sub_right_inj.mp (add_right_cancel (h₁.trans h₂.symm))
  simp only [state,ox g u,ox g v,oy g u,oy g v,hx,hy,eq]

abbrev Carrier := ∀ d : Boxes P, Equiv.Perm (Set.range (T.state d))

def rep : G →* T.Carrier := MonoidHom.pi fun d => permRep _ (T.stable d)

theorem recover (g : G) (d : Boxes P) :
    T.rep g d (Set.rangeFactorization (T.state d) 1) =
      Set.rangeFactorization (T.state d) g :=
  (perm_eval _ (T.stable d) g 1).trans (by rw [mul_one])

def decode (w : T.Carrier) (a : Rows P) (c : Cols P) : ZMod p :=
  (T.sheets a c).proj (w (a,c) (Set.rangeFactorization (T.state (a,c)) 1)).val.2.2 -
    (T.sheets a c).offset

theorem decode_rep (g : G) (a : Rows P) (c : Cols P) :
    T.decode (T.rep g) a c = value (T.sheets a c) g := by
  unfold decode
  rw [recover]
  rfl

theorem rep_fixed (g : G) (h : ∀ d u, T.state d (u⁻¹*g*u) = T.state d 1) :
    T.rep g = 1 :=
  funext fun d => perm_fixed _ (T.stable d) g (h d)

def Bounded (b : ℕ) : Prop :=
  ∀ d, (Set.range (T.state d)).Finite ∧ Nat.card (Set.range (T.state d)) ≤ b

theorem of_modules (b : ℕ) (hm : ∀ d, Finite (T.sheet d).M)
    (hn : ∀ d, Finite (T.sheet d).N) (ha : ∀ d, Finite (T.sheet d).A)
    (hc : ∀ d, Nat.card (T.sheet d).M * (Nat.card (T.sheet d).N * Nat.card (T.sheet d).A) ≤ b) :
    T.Bounded b := by
  intro d
  have := hm d
  have := hn d
  have := ha d
  refine ⟨Set.toFinite _, (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_⟩
  rw [Nat.card_prod,Nat.card_prod]
  exact hc d

variable {b : ℕ}

theorem finite (hb : T.Bounded b) : Finite T.Carrier := by
  have : ∀ d, Finite (Set.range (T.state d)) := fun d => (hb d).1.to_subtype
  unfold Carrier
  infer_instance

def bound (P : Plan p l Λ) (b : ℕ) := b.factorial ^ Fintype.card (Boxes P)

theorem card (hb : T.Bounded b) : Nat.card T.Carrier ≤ bound P b := by
  have : ∀ d, Finite (Set.range (T.state d)) := fun d => (hb d).1.to_subtype
  rw [Carrier,Nat.card_pi,bound,← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod
  intro d _
  rw [Nat.card_perm]
  exact Nat.factorial_le (hb d).2

theorem locallyConstant [TopologicalSpace G] [ContinuousMul G] (hb : T.Bounded b)
    (hl : ∀ d, IsLocallyConstant (T.sheet d).x ∧ IsLocallyConstant (T.sheet d).y ∧
      IsLocallyConstant (T.sheet d).b) : IsLocallyConstant T.rep := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have aux (d : Boxes P) : ∀ᶠ h in nhds g, T.rep h d = T.rep g d := by
    have := (hb d).1.to_subtype
    obtain ⟨hx,hy,hb'⟩ := hl d
    exact (IsLocallyConstant.iff_eventually_eq _).mp
      (perm_lc _ (T.stable d) (hx.prodMk (hy.prodMk hb'))) g
  filter_upwards [eventually_all.mpr aux] with h hh
  exact funext hh

end Archive
end QAProbe
#print axioms QAProbe.Archive.decode_rep
#print axioms QAProbe.Archive.card
#print axioms QAProbe.Archive.locallyConstant
#print axioms QAProbe.Archive.rep_fixed
