import Bridge.ThetaScalar
import Bridge.Points

/-!
# The scalar comparison on the point groups used for local Kummer theory
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
namespace ECPoints.Theta
open OAI.NumberTheory.Transcendence Modularity
open OAI.NumberTheory.RankCircuits.XL.Reef
open Curve

variable {K M : Type} [Field K] [Field M] [IsAlgClosed K] [IsAlgClosed M]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ)

abbrev base (i : ℚ →+* K) := (model E).map i
def project (i : ℚ →+* K) : Pt (E.map i) ≃+ (base E i).Pt := (affine (base E i)).symm

def compare (i : ℚ →+* K) (A B X Y : Pt (E.map i)) : Kˣ :=
  (scalar n (project E i A) (project E i B) (project E i X) (project E i Y)).toMul

omit [IsAlgClosed K] [IsAlgClosed M] in
theorem project_map (i : ℚ →+* K) (f : K →+* M) (A : Pt (E.map i)) :
    project E (f.comp i) (Pt.map f rfl A) = (project E i A).map f := by
  apply (affine ((base E i).map f)).injective
  rw [affine_map]
  change affine (base E (f.comp i)) ((affine _).symm _) = Pt.map _ _ (affine _ ((affine _).symm _))
  erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

theorem compare_map (i : ℚ →+* K) (f : K →+* M) (j : ℚ →+* M) (e : f.comp i = j)
    (A B X Y : Pt (E.map i)) (hx : n • X = 0) (hy : n • Y = 0) :
    let t := Pt.map f (congrArg E.map e)
    (compare E n j (t A) (t B) (t X) (t Y)).val = f (compare E n i A B X Y).val := by
  subst j
  dsimp only [compare]
  erw [project_map E i f A,project_map E i f B,project_map E i f X,project_map E i f Y]
  exact scalar_map n _ _ _ _ (by rw [← map_nsmul,hx,map_zero]) (by rw [← map_nsmul,hy,map_zero]) f

variable (i : ℚ →+* K)

def torsion (X : Pt (E.map i)) (hx : n • X = 0) : (base E i).torsion n :=
  ⟨project E i X,show n • project E i X = 0 by rw [← map_nsmul,hx,map_zero]⟩

theorem compare_cup (law : EC.WeilLaw (base E i) n) (A B X Y R S : Pt (E.map i))
    (hx : n • X = 0) (hy : n • Y = 0) (hr : n • R = 0) (hs : n • S = 0) :
    compare E n i A B X Y * compare E n i (A+X) (B+Y) R S /
      compare E n i A B (X+R) (Y+S) =
    EC.wei (torsion E n i X hx) (torsion E n i S hs) := by
  let P := torsion E n i X hx
  let Q := torsion E n i Y hy
  let T := torsion E n i R hr
  let U := torsion E n i S hs
  have e := congrArg Additive.toMul (scalar_cup (project E i A) (project E i B) P Q T U)
  have h := pair_is_weil P U (law.isWeil P U)
  unfold compare
  rw [map_add,map_add,map_add,map_add]
  exact e.trans h

variable [CharZero K] [CharZero M]

theorem compare_act (f : K →+* M) (A B X Y : Pt (spread E K)) (hx : n • X = 0) (hy : n • Y = 0) :
    (compare E n (Rat.castHom M) (Pt.act f A) (Pt.act f B) (Pt.act f X) (Pt.act f Y)).val =
    f (compare E n (Rat.castHom K) A B X Y).val :=
  compare_map E n (Rat.castHom K) f (Rat.castHom M) (Subsingleton.elim ..) A B X Y hx hy

end ECPoints.Theta
