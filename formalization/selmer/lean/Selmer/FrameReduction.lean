import Selmer.FramePair
import Selmer.CycloDigits
import Selmer.ArithDual
/-!
# Reduction of the two-dimensional group algebra representation
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι p) (d : Γ →* J)
  (prime : Function.Surjective (Int.cast : ℤ → k))

abbrev B (C : Cyclo.Data J k p) (m : ℕ) (ι : Type*) := GroupRing (C.R m) (Switches ι p)

def atLevel (m : ℕ) := baseLevel a ν (C.fJ m) (C.onto m) (C.ker m)
def atResidue := level (π := C.π) (m := 1) a C.ρ C.surj
  (fun x => by rw [pow_one]; exact C.kernel x)

abbrev ρ (ι : Type*) [Fintype ι] [DecidableEq ι] := residue (Switches ι p) (C.residue hm)
abbrev reduceV (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  (mapVector (ι := Two) (ρ C hm ι)).toAddMonoidHom

omit [StarRing k] [TrivialStar k] in
theorem reduce_scalar (r : C.R m) : ρ C hm ι (scalar _ r) = C.residue hm r :=
  congrArg (C.residue hm) (eval_scalar 1 r)

omit [StarRing k] [TrivialStar k] in
theorem reduce_gen (g : Switches ι p) : ρ C hm ι (gen (C.R m) g) = 1 :=
  (congrArg (C.residue hm) (eval_gen 1 g)).trans (map_one _)

omit [StarRing k] [TrivialStar k] in
theorem surj : Function.Surjective (ρ C hm ι) :=
  residue_surjective (C.residue_onto hm)

abbrev bigChar (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :=
  (scalar (Switches ι p)).toMonoidHom.comp ((C.fJ m).toMonoidHom.comp d)
abbrev smallChar := C.ρ.toMonoidHom.comp d

omit [StarRing k] [TrivialStar k] in
theorem action_reduce (g : Γ) (x : Two → B C m ι) :
    reduceV C hm ι (universal (reduce a (C.fJ m)) ν g x) =
    action a C.ρ g (reduceV C hm ι x) := by
  change (ρ C hm ι) ∘ (gen (C.R m) (ν g) • (((a g).map (C.fJ m)).map (scalar _) *ᵥ x)) =
    (1 : k) • ((a g).map C.ρ *ᵥ ((ρ C hm ι) ∘ x))
  have e := (ρ C hm ι).map_mulVec (((a g).map (C.fJ m)).map (scalar _)) x
  have mapped : (((a g).map (C.fJ m)).map (scalar _)).map (ρ C hm ι) = (a g).map C.ρ :=
    Matrix.ext fun i j => reduce_scalar C hm (C.fJ m (a g i j))
  rw [mapped] at e
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,reduce_gen,one_mul,e]

def transition : Chart.Transition (reduceV C hm ι) (form (B C m ι)) (bigChar C d ι m)
    (form k) (smallChar C d) (universal (reduce a (C.fJ m)) ν) (action a C.ρ) where
  ρ := ρ C hm ι
  surj := surj C hm
  onto := (QuotientKernel.vector (surj (ι := ι) C hm)).surj
  smul := (mapVector (ι := Two) (ρ C hm ι)).map_smulₛₗ
  act := action_reduce C hm a ν
  pair x y := by
    have hs := residue_star (G := Switches ι p) (C.residue_star prime hm)
    change ρ C hm ι (x 0 * star (y 1) - x 1 * star (y 0)) =
      ρ C hm ι (x 0) * star (ρ C hm ι (y 1)) - ρ C hm ι (x 1) * star (ρ C hm ι (y 0))
    change ∀ r, ρ C hm ι (star r) = ρ C hm ι r at hs
    rw [map_sub,map_mul,map_mul,hs,hs,star_trivial,star_trivial]
  char g := reduce_scalar C hm (C.fJ m (d g))

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.transition
