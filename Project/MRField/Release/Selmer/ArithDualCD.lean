import MRField.Release.Selmer.ArithDualComplex
import MRField.Release.Selmer.ScalarRealH3

/-!
# Ordinary cohomological dimension supplies the bar-complex vanishings

The arithmetic bound is stated for finite continuous representations.
We identify the complex of cochains landing in a stable submodule
with the ordinary complex for the restricted representation, and
identify the scalar-twist differential with its curried formula.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary ContinuousFibre ContinuousTail ResidualSplitting

universe u
variable {Γ S : Type*} [Group Γ]

/-- Cohomological dimension at most two for finite k-representations. -/
def CD (k : Type u) [Field k] (N : Γ → Filter Γ) : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module k W] [Finite W]
    (L : Γ →* Module.End k W) (mul : MulCont N) (act : LC₁ N L) (i : ℕ),
    Subsingleton (ordinary (d L mul act (i+2)) (d L mul act (i+3)))

variable {k W : Type u} [Field k] [AddCommGroup W] [Module k W]
  {N : Γ → Filter Γ} (L : Γ →* Module.End k W) (U : Submodule k W)
  (stable : ∀ g x, x ∈ U → L g x ∈ U)

def subAction : Γ →* Module.End k U where
  toFun g := (L g).restrict (fun x hx => stable g x hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change L 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change L (g*h) x.val = L g (L h x.val)
    rw [map_mul]; rfl

theorem subAction_lc (act : LC₁ N L) : LC₁ N (subAction L U stable) := by
  intro g
  apply (act g).mono
  intro h e
  apply LinearMap.ext
  intro x
  exact Subtype.ext (congrArg (fun l : Module.End k W => l x.val) e)

theorem sub_internal (n : ℕ) (a : Args Γ n → U) (g : Γ) (t : Args Γ n) :
    (internal n a g t).val = internal n (fun i => (a i).val) g t := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change (a (g*t.1,t.2)).val -
        (internal n (fun u => a (g,u)) t.1 t.2).val =
      (a (g*t.1,t.2)).val - internal n (fun u => (a (g,u)).val) t.1 t.2
    rw [ih]

theorem sub_d (mul : MulCont N) (act : LC₁ N L) (n : ℕ) (x : Co k U N n) :
    values1Iso U (argFilter N (n+1))
      (d (subAction L U stable) mul (subAction_lc L U stable act) n x) =
    posD L U mul act stable n (values1Iso U (argFilter N n) x) := by
  apply Subtype.ext
  funext t
  exact congrArg (L t.1 (x.val t.2).val - ·) (sub_internal U n x.val t.1 t.2)

theorem positive_CD [Finite W] (cd : CD k N) (mul : MulCont N) (act : LC₁ N L) (i : ℕ) :
    Subsingleton (ordinary (posD L U mul act stable (i+2))
      (posD L U mul act stable (i+3))) := by
  apply subsingleton_of_exact
  intro y hy
  obtain ⟨x,rfl⟩ := (values1Iso U (argFilter N (i+3))).surjective y
  rw [← sub_d] at hy
  obtain ⟨a,ha⟩ := vanishes_of_subsingleton
    (cd U (subAction L U stable) mul (subAction_lc L U stable act) i) x
    ((values1Iso U _).map_eq_zero_iff.mp hy)
  exact ⟨values1Iso U _ a,by rw [← sub_d,ha]⟩

theorem field_CD [Finite W] {A : Sites Γ S} {L : Γ →* Module.End k W}
    {O : ∀ v, A.D v → Filter (A.D v)} {G : Diagram A L N O}
    (T : Extension G) (glcd : CD k N) (places : ∀ v, CD k (O v)) : T.FieldCD where
  gl := glcd W L G.mul G.act
  loc v := places v W (L.comp (A.loc v)) (G.local_mul v) (G.action v)
  pos v := positive_CD _ (T.U v) (T.stable v) (places v) (G.local_mul v) (G.action v)

open ScalarRealization ScalarRealization.Compact

def scalarAction (χ : Γ →* k) : Γ →* Module.End k k where
  toFun g := LinearMap.mulLeft k (χ g)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

theorem scalar_CD [Finite k] {χ : Γ →* k} (H : Conditions χ N)
    (cd : CD k N) : Vanishing χ N := by
  have act : LC₁ N (scalarAction χ) :=
    fun g => (H.lc g).mono fun _ h => congrArg (LinearMap.mulLeft k) h
  intro c hc dc
  let x : Co k k N 3 := ⟨pack3 c,pack3_lc hc⟩
  have hx : d (scalarAction χ) H.mul act 3 x = 0 := by
    apply Subtype.ext
    funext t
    rcases t with ⟨a,b,g,h,⟨⟩⟩
    change bar (scalarAction χ) 3 (pack3 c) (a,b,g,h,PUnit.unit) = 0
    rw [← show d₃ χ c a b g h = 0 from congrFun (congrFun (congrFun (congrFun dc a) b) g) h]
    simp only [bar,internal,pack3,d₃,scalarAction,MonoidHom.coe_mk,OneHom.coe_mk,
      LinearMap.mulLeft_apply,LinearMap.coe_mk,AddHom.coe_mk]
    abel
  obtain ⟨z,hz⟩ := vanishes_of_subsingleton (cd k (scalarAction χ) H.mul act 0) x hx
  refine ⟨unpack2 z.val,unpack2_lc z.property,?_⟩
  funext a b g
  have e : bar (scalarAction χ) 2 z.val (a,b,g,PUnit.unit) = c a b g :=
    congrFun (congrArg Subtype.val hz) (a,b,g,PUnit.unit)
  rw [← e]
  simp only [bar,internal,unpack2,d₂,scalarAction,MonoidHom.coe_mk,OneHom.coe_mk,
    LinearMap.mulLeft_apply]
  abel

end Selmer.ArithDual

#print axioms Selmer.ArithDual.sub_d
#print axioms Selmer.ArithDual.positive_CD
#print axioms Selmer.ArithDual.field_CD
#print axioms Selmer.ArithDual.scalar_CD
