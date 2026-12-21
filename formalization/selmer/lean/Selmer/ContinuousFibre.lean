import Selmer.Arithmetic
import Selmer.ContinuousFibreProjective

/-!
# Inflated representatives in the continuous Selmer fibre

For an old prime or a marked prime the positive representative is zero.
For every other place, membership in the chosen local image is a finite
local input. Inflation from the finite quotient then gives continuous
representatives, including the degree-two variation. We extend the
degree-one representatives linearly and compute their differential.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousFibre.Diagram
open Filter Primitive DualNumber TrivSqZeroExt
open Frobenius Boundary OldPrimes Inflation CochainLift EquationSix

variable {R W Γ Λ S ι : Type*} [CommRing R] [StarRing R]
  [AddCommGroup W] [Module R W] [Group Γ] [Group Λ]
  {f : Translation.Form R W} {A : Sites Γ S} {H : Sites Λ S}
  {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  {c : Cochain f Γ ι} {dir : Direction Γ R} {s : Square H A}
  (F : Diagram H ((Jet.L c dir).comp s.π) N O) (u : S → ι → W)
  [DecidableEq S] {old : Finset S}
  (K : Kummer A c.χ old)
  (gen : ∀ v, v = A.q₀ ∨ v = A.q₁ → ∀ g, ∃ (n : ℕ) (a : A.D v),
    a ∈ A.inertia v ∧ g = A.fr v ^ n * a)
  (gl : LC₁ N s.π) (ll : ∀ v, LC₁ (O v) (s.r v))
  (ho : OldData A old c u)
  (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
  (fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ a, dir.ψ (A.loc v a) = 0)

include gl ll in
theorem contains_of_pos
    (pos : ∀ i v, (fun g => Jet.incl R (Square.pos c A (OldPrimes.extend A c u) i v
      (s.r v g))) ∈ (F.pos v).u1) :
    Arithmetic.Contains (c := c) (X := F.X) (Y := F.Y) s u := by
  constructor
  · intro x i h
    refine (F.mem_X _).mpr ⟨?_,pos i⟩
    intro g
    exact (gl g).mono fun _ e => by dsimp only [Square.rawOne]; rw [e]
  · intro z
    refine (F.mem_Y _).mpr ⟨?_,fun v => (F.pos v).u2.zero_mem,?_⟩
    · intro g h
      exact ⟨_,gl g,_,gl h,fun i hi j hj => by dsimp only [Square.rawTwo]; rw [hi,hj]⟩
    · intro v g
      exact (ll v g).mono fun _ e => by dsimp only [Square.rawTwo]; rw [e]

include K gen ho marks in
theorem pos_zero (i : ι) (v : S) (hv : v ∈ old ∨ v = A.q₀ ∨ v = A.q₁) :
    ∀ g, Square.pos c A (OldPrimes.extend A c u) i v g = 0 := by
  intro g
  apply sub_eq_zero.mpr
  rcases hv with h | h
  · obtain ⟨h₀,h₁⟩ := K.apart ⟨v,h⟩
    rw [OldPrimes.extend,if_neg (not_or.mpr ⟨h₀,h₁⟩)]
    exact (ho ⟨v,h⟩).1 g i
  · obtain ⟨hs,hi⟩ := marks v h
    exact (OldPrimes.split_mark A c u v h hs hi (gen v h)).1 g i

/-- All local conditions still to be checked for the representatives. -/
def AtFixed (old : Finset S) : Prop :=
  ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ i,
    (fun g => Jet.incl R (Square.pos c A u i v (s.r v g))) ∈ (F.pos v).u1

include K gen gl ll ho marks in
theorem contains (pos : F.AtFixed u old) :
    Arithmetic.Contains (c := c) (X := F.X) (Y := F.Y) s u := by
  apply F.contains_of_pos u gl ll
  intro i v
  by_cases h : v ∈ old ∨ v = A.q₀ ∨ v = A.q₁
  · have he := pos_zero u K gen ho marks i v h
    rw [show (fun g => Jet.incl R (Square.pos c A (OldPrimes.extend A c u) i v (s.r v g))) =
      (0 : H.D v → Jet.V R W) by funext g; rw [he]; rfl]
    exact (F.pos v).u1.zero_mem
  · obtain ⟨hn,hm⟩ := not_or.mp h
    obtain ⟨h₀,h₁⟩ := not_or.mp hm
    simpa only [Square.pos,OldPrimes.extend,if_neg hm] using pos v hn h₀ h₁ i

include K gen ho marks fixed in
theorem unchanged (i : ι) :
    Square.Unchanged A dir (Square.pos c A (OldPrimes.extend A c u) i) := by
  intro v
  by_cases h : v ∈ old ∨ v = A.q₀ ∨ v = A.q₁
  · exact Or.inr (pos_zero u K gen ho marks i v h)
  · obtain ⟨hn,hm⟩ := not_or.mp h
    obtain ⟨h₀,h₁⟩ := not_or.mp hm
    exact Or.inl (fixed v hn h₀ h₁)

variable (ok : Arithmetic.Contains (c := c) (X := F.X) (Y := F.Y) s u)

def liftColumn (i : ι) : F.X :=
  ⟨_,ok.1 (fun a => c.x a i) i (fun l => (OldPrimes.extend A c u) l i)⟩

variable [Fintype ι] [DecidableEq ι]

def lift : (ι → R[ε]) →ₗ[R[ε]] F.X :=
  (Pi.basisFun R[ε] ι).constr R[ε] (F.liftColumn u ok)

theorem reprs (i : ι) :
    (F.lift u ok (Pi.single i 1)).val =
      s.rawOne (fun a => c.x a i) (Square.pos c A (OldPrimes.extend A c u) i)
        (fun l => (OldPrimes.extend A c u) l i) := by
  rw [← Pi.basisFun_apply,lift,Basis.constr_basis]
  rfl

/-- The matrix of the first-order differential before passing to
cohomology. The positive part is zero in degree two. -/
def variation : (ι → R[ε]) →ₗ[R[ε]] F.Y :=
  (Pi.basisFun R[ε] ι).constr R[ε] (fun i =>
    ⟨_,ok.2 (Realization.variation A c dir (OldPrimes.extend A c u) i)⟩)

theorem variation_reprs (i : ι) :
    (F.variation u ok (Pi.single i 1)).val =
      s.rawTwo (Realization.variation A c dir (OldPrimes.extend A c u) i) := by
  rw [← Pi.basisFun_apply,variation,Basis.constr_basis]

include K gen ho marks fixed in
theorem lift_d :
    F.differential₁ ∘ₗ F.lift u ok = (ε : R[ε]) • F.variation u ok := by
  apply (Pi.basisFun R[ε] ι).ext
  intro i
  rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.smul_apply]
  apply Subtype.ext
  change RawFibre.diff H ((Jet.L c dir).comp s.π) (F.lift u ok (Pi.single i 1)).val =
    (ε : R[ε]) • (F.variation u ok (Pi.single i 1)).val
  rw [F.reprs u ok,F.variation_reprs u ok]
  let w := OldPrimes.extend A c u
  let z := delta A c dir (fun g => c.x g i) (Square.pos c A w i) (fun v => w v i)
  have h : coord Prod.fst z = 0 := by
    apply Prod.ext
    · funext g l
      change (dx c dir i g l).1 = 0
      rw [dx_exact]
    · funext v g
      change c.x (A.loc v g) i - Square.pos c A w i v g +
        (minusDh c dir (w v i) (A.loc v g)).1 = 0
      rw [Square.pos,minusDh_exact]
      dsimp only
      abel
  have hv : coord Prod.snd z = Realization.variation A c dir w i := by
    apply Prod.ext
    · rfl
    · funext v g
      exact zero_add _
  rw [s.difference c dir _ _ _ (unchanged u K gen ho marks fixed i)
    (Square.pos_closed c w i)]
  change s.rawTwo (R := R) (coord Prod.fst z) + (ε : R[ε]) • s.rawTwo (coord Prod.snd z) = _
  rw [h,hv,show s.rawTwo (R := R) (0 : Two A W) = 0 by rfl,zero_add]

include K gen ho marks fixed in
theorem cycle₁ {m : Ideal R[ε]} [hm : m.IsPrime] (x : ι → R[ε]) :
    F.differential₁ (F.lift u ok x) ∈ m • (⊤ : Submodule R[ε] F.Y) := by
  have he : (ε : R[ε]) ∈ m := hm.mem_of_pow_mem 2 (by
    rw [pow_two,eps_mul_eps]; exact m.zero_mem)
  rw [← LinearMap.comp_apply,F.lift_d u K gen ho marks fixed ok,LinearMap.smul_apply]
  exact Submodule.smul_mem_smul he (Submodule.mem_top : F.variation u ok x ∈
    (⊤ : Submodule R[ε] F.Y))

end Selmer.ContinuousFibre.Diagram

#print axioms Selmer.ContinuousFibre.Diagram.contains
#print axioms Selmer.ContinuousFibre.Diagram.lift
#print axioms Selmer.ContinuousFibre.Diagram.reprs
#print axioms Selmer.ContinuousFibre.Diagram.lift_d
#print axioms Selmer.ContinuousFibre.Diagram.cycle₁
