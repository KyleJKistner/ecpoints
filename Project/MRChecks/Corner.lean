import MRChecks.Obstruction
import MRChecks.Puncture
import MRChecks.Symbols

/-!
# Finite configurations admitting the punctured-box calculation

Pack the input data into a predicate indexed by the two actual
Frobenius values, their distinguished direction and the remaining
directions. Different samples can realize the same array entry with
different cochains and local actions. Neither the corrected cochains
nor the two defect equations are supplied by the witness.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Corner
open MRChecks.Obstruction MRChecks.Cochains MRChecks.Expansion
open MRChecks.Lifted MRChecks.Digits

variable {ι : Type} [DecidableEq ι] {p : ℕ}

inductive Witness (idx : ι) (J : Finset ι) (u₀ u₁ : ZMod p) : Prop where
  | cochains
    (G A' Place I : Type) [Group G] [AddCommGroup A'] [DistribMulAction G A']
    [AddCommGroup I] (C : Place → Type) [∀ v, AddCommGroup (C v)]
    (R M N A M' N' : Type) [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
    [DistribMulAction G M] [DistribMulAction G N] [DistribMulAction G A]
    [AddCommGroup M'] [AddCommGroup N'] [DistribMulAction G M'] [DistribMulAction G N']
    [Module (ZMod p) M] [Module (ZMod p) N] [Module (ZMod p) A] [SMulCommClass G (ZMod p) A]
    (π : R) (X : Box π idx J G (ZMod p) M M') (Y : Box π idx J G (ZMod p) N N')
    (B : M →+ N →+ A) (he : Equivariant G B)
    (hs : ∀ (t : ZMod p) x y, B (t • x) y = t • B x y)
    (B' : M' →+ N' →+ A') (he' : Equivariant G B')
    (proj : A →+ A') (hp : ∀ (g : G) a, proj (g • a) = g • proj a)
    (q : Pairing X Y B B' proj)
    (valid : (G → G → A') → Prop)
    (loc : ∀ v, (G → G → A') →+ C v) (inv : ∀ v, C v → I)
    (law : Reciprocity valid C loc inv)
    (P Q : Place → Type) [∀ i, AddCommGroup (P i)] [∀ i, AddCommGroup (Q i)]
    [∀ i, Module R (P i)] [∀ i, Module R (Q i)] [∀ i, Module R (C i)]
    (L : Tests X P) (K : Tests Y Q)
    (Lx : Ladder X L) (Ly : Ladder Y K)
    (places : Puncture.Places X Y L K B B' proj loc)
    (desc : (G → A) → Prop) (pt : Primitive.Data J places.projH places.obs desc)
    (eligible : Primitive.allowed J places.projH places.obs desc pt (cup B (old X) (old Y)))
    (ok : ∀ b, desc b → ∀ f g, FromHigh X L Lx f → FromHigh Y K Ly g →
      valid (fun i j => cup B' (formal X - upper X f) (upper Y g) i j -
        proj (cup B (prime X) (old Y) i j - psiCup (psi X) b i j)))
    (v w : Place) (diff : v ≠ w)
    (incl : ZMod p →+ I) (faithful : Function.Injective incl)
    (marks : Symbols.Pair proj loc inv places.obs desc (psi X) v w incl)
    (val₀ : Symbols.read proj loc inv places.obs desc (psi X) v w incl marks
      (Primitive.pick desc (cup B (old X) (old Y))) v = u₀)
    (val₁ : Symbols.read proj loc inv places.obs desc (psi X) v w incl marks
      (Primitive.pick desc (cup B (old X) (old Y))) w = u₁)

theorem equal {idx : ι} {J : Finset ι} {u₀ u₁ : ZMod p}
    (h : Witness idx J u₀ u₁) : u₁ = u₀ := by
  cases h with
  | cochains G A' Place I C R M N A M' N' π X Y
      B he hs B' he' proj hp q valid loc inv law P Q L K Lx Ly places desc pt eligible ok
      v w diff incl faithful marks val₀ val₁ =>
    let u := cup B (old X) (old Y)
    let b := Primitive.pick desc u
    have van := Puncture.vanish X Y L K B B' proj loc places
    have cl := Primitive.closed B he (old X) (old Y) (crossed X) (crossed Y)
    have hb : Primitive.Solves desc u b :=
      Primitive.obtain_solution J places.projH places.obs desc pt u eligible cl van
    have top (i) : places.obs i (fun g h => proj (u g h)) = 0 := by
      have h := van i J (Finset.Subset.refl J)
      rw [places.at_top] at h
      exact h
    have off := Symbols.elsewhere proj loc inv places.obs desc (psi X) v w incl marks b
    have signs := Symbols.signs proj loc inv places.obs desc (psi X) v w incl marks
      (additive X) u b hb top
    unfold b u at signs
    rw [val₀,val₁] at signs
    obtain ⟨cx,cy⟩ := Puncture.conditions X Y L K B B' proj loc places
    obtain ⟨f,fx,_⟩ := correct X L Lx cx
    obtain ⟨g,gy,eg⟩ := correct Y K Ly cy
    obtain ⟨F,hd,hd'⟩ := paired X (upper X f) (corrected X L Lx fx)
    have comparison := Puncture.sites X Y L K B B' proj loc places Lx Ly fx gy eg
    exact sub_eq_zero.mp (Obstruction.phase B he hs B' he' (old X) (prime X) (old Y)
      (crossed Y) (psi X) (additive X) b hb.2 (formal X - upper X f) (upper Y g)
      (corrected Y K Ly gy) proj hp F (insertTop X) (finalDigit X) hd hd'
      (matching X Y B B' proj q eg) valid (ok b hb.1 f g fx gy) loc inv law P Q π idx J
      comparison v w diff off incl faithful u₀ u₁ signs.1 signs.2)

end MRChecks.Corner
#print axioms MRChecks.Corner.equal
