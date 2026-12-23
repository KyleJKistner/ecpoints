import MRField.Release.Selmer.SplittingTransfer
import MRField.Release.Selmer.RowsLow

/-!
# Comparison of degree-two cohomology on continuous cochains

Only closed positive terms in degree two need to lift. Vanishing of
the local positive H² and the explicit lifts in degree one imply this
property. There is no requirement to lift residual cycles to integral
cycles or to identify cohomology with a tensor product.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Primitive Filter Bar Boundary RawFibre Subcomplex ContinuousFibre
open ResidualSplitting

variable {E k V W Γ S : Type*} [CommRing E] [Field k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {A : Sites Γ S} {N : Γ → Filter Γ} {M : ∀ v, A.D v → Filter (A.D v)}
  (F : Diagram A L N M) (G : Diagram A L₀ N M)
  {p : V →+ W} {m : Ideal E}
  (surj : Function.Surjective p)
  (act : ∀ g x, p (L g x) = L₀ g (p x))
  (positives : ∀ v, PositiveTerms p m (F.pos v) (G.pos v))
  (vanish : ∀ v, Erase (G.pos v))

include act positives vanish in
private theorem lift_positive (v : S) (z : A.D v → A.D v → W)
    (hz : z ∈ (G.pos v).u2) (closed : d2 (L₀.comp (A.loc v)) z = 0) :
    ∃ a ∈ (F.pos v).u2, ∀ g h, p (a g h) = z g h := by
  obtain ⟨b,hb,rfl⟩ := vanish v z hz closed
  obtain ⟨a,ha,he⟩ := (positives v).lift _ hb
  refine ⟨_,(F.pos v).mid _ ha,?_⟩
  intro g h
  simp only [d1,MonoidHom.comp_apply,map_add,map_sub,act,he]

include surj act positives vanish in
theorem lift_closed_two (z : G.Y) (hz : G.differential₂ z = 0) :
    ∃ a : F.Y, two A p a.val = z.val := by
  obtain ⟨hg,hu,hc⟩ := (G.mem_Y _).mp z.property
  obtain ⟨b,hb,eb⟩ := ProjectiveTables.c2_lift surj hg
  choose t ht et using fun v => lift_positive F G act positives vanish v _ (hu v)
    (congrArg (fun x : Three A W => x.2.1 v) ((G.criterion z).mp hz))
  choose w hw ew using fun v => ProjectiveTables.c1_lift surj (hc v)
  exact ⟨⟨(b,t,w),(F.mem_Y _).mpr ⟨hb,ht,hw⟩⟩,
    Prod.ext (funext fun g => funext (eb g)) (Prod.ext
      (funext fun v => funext fun g => funext (et v g)) (funext fun v => funext (ew v)))⟩

variable [Finite E] [m.IsMaximal] {n : ℕ}
  (hI : m ^ n = ⊥) (pos : ∀ v, (F.pos v).Terms)
  (ker : ∀ x, p x = 0 ↔ x ∈ m • (⊤ : Submodule E V))
  (low : ∀ v, LowTerms p (F.pos v) (G.pos v))

/-- All maps are the actual reductions in degrees one and two. -/
def compare_two :
    ResidualSplitting.Comparison m F.differential₁ F.differential₂
      G.differential₁ G.differential₂ := by
  let t := diagram_terms F G surj (fun x => (ker x).mp) positives
  let r : F.Y →+ G.Y :=
    { toFun z := ⟨two A p z.val,t.reduce z⟩
      map_zero' := Subtype.ext (map_zero (two A p))
      map_add' x y := Subtype.ext (map_add (two A p) x.val y.val) }
  refine
    { prev := fun x => ⟨oneAdd A p x.val,reduce_one F G low x⟩
      reduce := r
      onto_prev := ?_
      onto := ?_
      kernel := ?_
      comm := fun x => Subtype.ext (diff_map A act x.val)
      closed := ?_ }
  · intro x
    obtain ⟨a,ha⟩ := t.lift x
    exact ⟨a,Subtype.ext ha⟩
  · intro z hz
    obtain ⟨a,ha⟩ := lift_closed_two F G surj act positives vanish z hz
    exact ⟨a,Subtype.ext ha⟩
  · intro z
    rw [← two_zero_iff F hI pos ker z]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  · intro z
    rw [G.criterion,← three_zero_iff F hI pos ker,restrict₂_val,upper_map A act]
    rfl


end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.lift_closed_two
#print axioms Selmer.ResidualRows.compare_two

