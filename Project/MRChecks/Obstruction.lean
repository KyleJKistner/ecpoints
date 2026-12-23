import MRChecks.Sites
import MRChecks.Cochains

/-!
# Reciprocity at a punctured box

The local quotients may be taken on all two-cochains modulo continuous
boundaries. Place indexes the finite set consisting of the fixed support
and every prime used in the box. Validity asks for continuity and descent
to the global group unramified outside this set. Outside it, only the WHOLE
corrected cocycle needs to have trivial local class. An invariant is used
on genuine local cocycle classes only and may be filled in arbitrarily
elsewhere. There is no requirement of a linear extension to all cochains.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Obstruction

open MRChecks.Cochains MRChecks.Sites

variable {G A' Place I : Type} [Group G] [AddCommGroup A'] [DistribMulAction G A']
    [AddCommGroup I]

/-- The two-place consequence of global reciprocity. We include a validity
predicate for continuity and ramification away from the listed places. -/
def Reciprocity (valid : (G → G → A') → Prop) (C : Place → Type) [∀ v, AddCommGroup (C v)]
    (loc : ∀ v, (G → G → A') →+ C v) (inv : ∀ v, C v → I) : Prop :=
  ∀ u, valid u → (∀ g h k, d2 u g h k = 0) →
    ∀ v w, v ≠ w → (∀ i, i ≠ v → i ≠ w → loc i u = 0) →
      inv w (loc w u) + inv v (loc v u) = 0

variable {C : Place → Type} [∀ v, AddCommGroup (C v)] {F₀ : Type} [AddCommGroup F₀]

/-- Transfer from three separately restricted summands of a corrected
two-cocycle. Its first two summands cancel in the local quotients. -/
theorem transfer (valid : (G → G → A') → Prop)
    (loc : ∀ v, (G → G → A') →+ C v) (inv : ∀ v, C v → I)
    (law : Reciprocity valid C loc inv)
    (U V W : G → G → A') (ok : valid (U - (V-W)))
    (coc : ∀ g h k, d2 (U - (V-W)) g h k = 0)
    (eq : ∀ i, loc i U = loc i V) (v w : Place) (diff : v ≠ w)
    (off : ∀ i, i ≠ v → i ≠ w → loc i W = 0)
    (incl : F₀ →+ I) (faithful : Function.Injective incl) (x y : F₀)
    (r₀ : inv v (loc v W) = -incl x) (r₁ : inv w (loc w W) = incl y) : y - x = 0 := by
  have here (i : Place) : loc i (U - (V-W)) = loc i W := by
    rw [map_sub,map_sub,eq,sub_sub_cancel]
  have zero := law _ ok coc v w diff (fun i a b => (here i).trans (off i a b))
  rw [here,here,r₀,r₁,← sub_eq_add_neg, ← map_sub] at zero
  exact faithful (zero.trans (map_zero incl).symm)

variable {ι R M N A M' N' S F : Type} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
    [DistribMulAction G M] [DistribMulAction G N] [DistribMulAction G A]
    [AddCommGroup M'] [AddCommGroup N'] [DistribMulAction G M'] [DistribMulAction G N']
    [CommRing S] [Module S M] [Module S A] [SMulCommClass G S A]

/-- The punctured-box obstruction. The old secondary primitive, defect
equations, orthogonality, two local readings and reciprocity are inputs.
The local comparisons, the cocycle equation for the correction and the
resulting vanishing of the difference of readings are conclusions. -/
theorem phase (B : M →+ N →+ A) (he : Equivariant G B)
    (hs : ∀ (t : S) x y, B (t • x) y = t • B x y)
    (B' : M' →+ N' →+ A') (he' : Equivariant G B')
    (x y : G → M) (z : G → N) (hz : Crossed z)
    (ψ : G → S) (hψ : ∀ g h, ψ (g*h) = ψ g + ψ h)
    (b : G → A) (hb : ∀ g h, d1 b g h = cup B x z g h)
    (δ : G → M') (z' : G → N') (hz' : Crossed z')
    (proj : A →+ A') (hp : ∀ (g : G) a, proj (g • a) = g • proj a)
    (f : G → G → F) (t : F → M) (s : F → M')
    (hd : ∀ g h, d1 y g h + ψ g • (g • x h) = t (f g h))
    (hd' : ∀ g h, d1 δ g h = s (f g h))
    (hpair : ∀ (a : F) (g k : G), B' (s a) (g • z' k) = proj (B (t a) (g • z k)))
    (valid : (G → G → A') → Prop)
    (ok : valid (fun i j => cup B' δ z' i j - proj (cup B y z i j - psiCup ψ b i j)))
    (loc : ∀ v, (G → G → A') →+ C v) (inv : ∀ v, C v → I)
    (law : Reciprocity valid C loc inv)
    (P Q : Place → Type) [∀ i, AddCommGroup (P i)] [∀ i, AddCommGroup (Q i)]
    [∀ i, Module R (P i)] [∀ i, Module R (Q i)] [∀ i, Module R (C i)]
    (π : R) (idx : ι) (J : Finset ι)
    (sites : ∀ i, Comparison ι R (P i) (Q i) (C i) π idx J
      (loc i (cup B' δ z')) (loc i (fun g h => proj (cup B y z g h))))
    (v w : Place) (diff : v ≠ w)
    (off : ∀ i, i ≠ v → i ≠ w → loc i (fun g h => proj (psiCup ψ b g h)) = 0)
    (incl : F₀ →+ I) (faithful : Function.Injective incl) (u₀ u₁ : F₀)
    (r₀ : inv v (loc v (fun g h => proj (psiCup ψ b g h))) = -incl u₀)
    (r₁ : inv w (loc w (fun g h => proj (psiCup ψ b g h))) = incl u₁) : u₁ - u₀ = 0 := by
  let U := cup B' δ z'
  let V := fun g h => proj (cup B y z g h)
  let W := fun g h => proj (psiCup ψ b g h)
  have ident : U - (V-W) =
      fun g h => cup B' δ z' g h - proj (cup B y z g h - psiCup ψ b g h) := by
    funext g h
    simp only [U,V,W,Pi.sub_apply,map_sub]
  have coc : ∀ g h k, d2 (U - (V-W)) g h k = 0 := by
    rw [ident]
    exact corrected_cocycle B he hs B' he' x y z hz ψ hψ b hb δ z' hz' proj hp
      f t s hd hd' hpair
  exact transfer valid loc inv law U V W (by rw [ident]; exact ok) coc
    (fun i => Sites.compare (sites i)) v w diff off incl faithful u₀ u₁ r₀ r₁

end MRChecks.Obstruction
#print axioms MRChecks.Obstruction.phase
