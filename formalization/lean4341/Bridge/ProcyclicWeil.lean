import Bridge.ProcyclicTate
import Bridge.PrimeMixed
import Selmer.FrameFixed

/-!
# Weil levels and cyclotomic reductions on the restricted Galois group

The integral character is the descended cyclotomic character. At every
precision it is the scalar used for the local trace construction. The
pairing is pulled back on the actual finite torsion groups.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL
open Arithmetic (supQ)
open Selmer Selmer.SwitchRing.Frame.Arithmetic
open Function Topology

section Character
variable (p : Nat.Primes) {s : Set Nat.Primes} (hp : p ∈ s)

theorem power_π (n : ℕ) (g : North.GQ) :
    Prime.powerCharacter hp n (π s g) = PadicInt.toZModPow n (Tate.character p g) :=
  absolute_modCyc_pow p g n

include hp in
theorem cycl_kernel : (π s).ker ≤ (Tate.character p).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [← power_π p hp,MonoidHom.mem_ker.mp hg,map_one,map_one]

noncomputable def tateCharacter : GKS (supQ s) →* ℤ_[p] :=
  descendAction s (Tate.character p) (cycl_kernel p hp)

theorem tateCharacter_π (g : North.GQ) : tateCharacter p hp (π s g) = Tate.character p g :=
  descendAction_π s _ _ _

theorem tateCharacter_mod (n : ℕ) (g : GKS (supQ s)) :
    PadicInt.toZModPow n (tateCharacter p hp g) = Prime.powerCharacter hp n g := by
  obtain ⟨g,rfl⟩ := π_surjective s g
  rw [tateCharacter_π,power_π]

theorem tateCharacter_first (g : GKS (supQ s)) :
    PadicInt.toZMod (tateCharacter p hp g) = Prime.character hp g := by
  obtain ⟨g,rfl⟩ := π_surjective s g
  rw [tateCharacter_π]
  exact (π_tate p (Detection.away hp) g).symm

end Character


variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
local notation "D" => tateData E p hp good
local notation "a" => tateCharacter p hp

noncomputable def tatePair (n : ℕ) : (D).torsion n →+ (D).torsion n →+ Tate.C p n :=
  AddMonoidHom.mk' (fun x =>
    ((Tate.levels E p).pair n (levelEquiv E p hp good n x)).comp
      (levelEquiv E p hp good n).toAddMonoidHom) (by
    intro x y
    ext z
    simp only [map_add,AddMonoidHom.add_apply,AddMonoidHom.comp_apply])

theorem tatePair_apply (n : ℕ) (x y : (D).torsion n) :
    tatePair E p hp good n x y =
      (Tate.levels E p).pair n (levelEquiv E p hp good n x) (levelEquiv E p hp good n y) := rfl

noncomputable def tateLevels : (D).WeilLevels (a) where
  pair := tatePair E p hp good
  alt _ _ := (Tate.levels E p).alt _ _
  first := by
    obtain ⟨x,y,h⟩ := (Tate.levels E p).first
    obtain ⟨x,rfl⟩ := (levelEquiv E p hp good 1).surjective x
    obtain ⟨y,rfl⟩ := (levelEquiv E p hp good 1).surjective y
    exact ⟨x,y,h⟩
  step n x y := by
    rw [tatePair_apply,tatePair_apply,level_descend,level_descend]
    exact (Tate.levels E p).step _ _ _
  equiv n g x y := by
    obtain ⟨g,rfl⟩ := π_surjective s g
    rw [tatePair_apply,tatePair_apply,level_translate,level_translate,tateCharacter_π]
    exact (Tate.levels E p).equiv _ _ _ _


theorem tateLevels_perfect (n : ℕ) (y : (D).torsion n)
    (h : ∀ x, (tateLevels E p hp good).pair n x y = 0) : y = 0 := by
  apply (levelEquiv E p hp good n).injective
  rw [map_zero]
  apply Tate.perfect E p n
  intro x
  obtain ⟨x,rfl⟩ := (levelEquiv E p hp good n).surjective x
  exact h x

theorem ordinary_mod (n : ℕ) (x : ℤ_[p]) :
    (D).ordinary n x = PadicInt.toZModPow n x := by
  rw [TateData.ordinary,← map_intCast (PadicInt.toZModPow n)]
  exact ((Auto.residue_eq_iff p n _ _).mpr ((D).O.approx_spec n x)).symm

variable {J : Type} [CommRing J] [StarRing J]
  (C : Cyclo.Data J (ZMod p) p.val) (f : ℤ_[p] →+* J)

theorem multiplier_eq (r : ℕ) :
    (D).multiplier C f r (a) = Prime.powerCharacter hp r := by
  apply MonoidHom.ext
  intro g
  exact (ordinary_mod E p hp good r _).trans (tateCharacter_mod p hp r g)

theorem tate_det {m r : ℕ} (bound : m ≤ (p.val-1)*r) (g : GKS (supQ s)) :
    SwitchRing.Frame.coeff C (D).prime bound (Prime.powerCharacter hp r g) =
      C.fJ m ((f.toMonoidHom.comp (a)) g) := by
  rw [← multiplier_eq E p hp good C f]
  exact (D).multiplier_reduce C f r (a) bound g


omit [E.IsElliptic] in
theorem coeff_residue (x : ℤ_[p]) : C.ρ (f x) = PadicInt.toZMod x := by
  let i : ℕ := (PadicInt.toZMod x).val
  have hi : (i : ZMod p) = PadicInt.toZMod x := ZMod.natCast_zmod_val _
  obtain ⟨u,hu⟩ := (Bridge.residue p.val (x-i)).mp (by rw [map_sub,map_natCast,hi,sub_self])
  rw [← hi,sub_eq_iff_eq_add.mp hu,map_add,map_mul,map_natCast,map_natCast,map_add,map_mul,
    map_natCast,map_natCast,C.char,zero_mul,zero_add]

omit [E.IsElliptic] in
theorem tate_small :
    SwitchRing.Frame.smallChar C (f.toMonoidHom.comp (a)) = Prime.character hp :=
  MonoidHom.ext fun g => (coeff_residue p C f _).trans (tateCharacter_first p hp g)

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.tateCharacter
#print axioms ECPoints.Global.NorthBridge.tateCharacter_mod
#print axioms ECPoints.Global.NorthBridge.tateLevels
#print axioms ECPoints.Global.NorthBridge.tateLevels_perfect
#print axioms ECPoints.Global.NorthBridge.multiplier_eq
#print axioms ECPoints.Global.NorthBridge.tate_det
#print axioms ECPoints.Global.NorthBridge.tate_small
