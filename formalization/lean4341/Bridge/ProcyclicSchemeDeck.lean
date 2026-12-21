import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Projection

/-!
# Endomorphisms induced by a map of the covering scheme

For a group A over X and its pullback to Y, evaluate a section of the
restriction of scalars on a commuting square. A deck map changes the
map to Y, leaving the point of A over X as the value of the square.
The square may be arbitrary, so the formula applies directly to sheets.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 270000

namespace ECPoints.Global.CyclotomicVariety
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD
open Function
open scoped Classical

namespace Restriction

variable {X Y T U T' U' : Scheme.{0}} {f : Y ⟶ X}
  {R A : AGp X} {G : AGp Y}
  (r : WeilRes f R G) (c : AGp.Cart f G A)
  {t : T ⟶ X} {u : U ⟶ Y} {v : U ⟶ X}
  {t' : T' ⟶ X} {u' : U' ⟶ Y} {v' : U' ⟶ X}

def value (g : U ⟶ T) (e : g ≫ t = v) (h : u ≫ f = v) : Sec R t →+ Sec A v :=
  (Sec.cart c h).toAddMonoidHom.comp (r.proj g (e.trans h.symm))

lemma value_natural {g : U ⟶ T} {g' : U' ⟶ T'}
    (e : g ≫ t = v) (h : u ≫ f = v) (e' : g' ≫ t' = v') (h' : u' ≫ f = v')
    {a : T' ⟶ T} {b : U' ⟶ U} (ha : a ≫ t = t') (hb : b ≫ u = u')
    (hv : b ≫ v = v') (w : g' ≫ a = b ≫ g) (x : Sec R t) :
    value r c g' e' h' (Sec.pull a ha x) = Sec.pull b hv (value r c g e h x) := by
  change Sec.cart c h' (r.proj g' (e'.trans h'.symm) (Sec.pull a ha x)) =
    Sec.pull b hv (Sec.cart c h (r.proj g (e.trans h.symm) x))
  rw [r.natural (e.trans h.symm) (e'.trans h'.symm) ha hb w]
  exact Sec.ext (Category.assoc ..)


def universal (t : T ⟶ X) : Sec R t ≃+ Sec A (pullback.fst t f ≫ t) :=
  (r.equiv (IsPullback.of_hasPullback t f)).trans
    (Sec.cart c pullback.condition.symm)

lemma universal_apply (x : Sec R t) :
    universal r c t x =
      value r c (pullback.fst t f) rfl pullback.condition.symm x := rfl

variable (δ : Y ⟶ Y) (d : δ ≫ f = f)

def changeSheet (t : T ⟶ X) : Sec R t →+ Sec R t :=
  (universal r c t).symm.toAddMonoidHom.comp
    (value r c (pullback.fst t f) rfl (u := pullback.snd t f ≫ δ)
      (by rw [Category.assoc,d,pullback.condition]))

lemma universal_change (x : Sec R t) :
    universal r c t (changeSheet r c δ d t x) =
      value r c (pullback.fst t f) rfl (u := pullback.snd t f ≫ δ)
        (by rw [Category.assoc,d,pullback.condition]) x :=
  (universal r c t).apply_symm_apply _

lemma restrict_value {g : U ⟶ T} {g' : U' ⟶ T}
    (e : g ≫ t = v) (h : u ≫ f = v) (e' : g' ≫ t = v') (h' : u' ≫ f = v')
    {b : U' ⟶ U} (hb : b ≫ u = u') (hv : b ≫ v = v') (w : b ≫ g = g')
    (x : Sec R t) :
    value r c g' e' h' x = Sec.pull b hv (value r c g e h x) := by
  simpa only [Sec.pull_id] using value_natural r c e h e' h' (Category.id_comp t)
    hb hv ((Category.comp_id _).trans w.symm) x

lemma value_change (g : U ⟶ T) (e : g ≫ t = v) (h : u ≫ f = v) (x : Sec R t) :
    value r c g e h (changeSheet r c δ d t x) =
      value r c g e (u := u ≫ δ) (by rw [Category.assoc,d,h]) x := by
  let b := pullback.lift g u (e.trans h.symm)
  have hf : b ≫ pullback.fst t f = g := pullback.lift_fst ..
  have hs : b ≫ pullback.snd t f = u := pullback.lift_snd ..
  have hv : b ≫ pullback.fst t f ≫ t = v := by rw [← Category.assoc,hf,e]
  have hd : b ≫ pullback.snd t f ≫ δ = u ≫ δ := by rw [← Category.assoc,hs]
  rw [restrict_value r c rfl pullback.condition.symm e h hs hv hf,← universal_apply,
    universal_change,← restrict_value r c _ _ e _ hd hv hf]


lemma value_pull (a : T' ⟶ T) (ha : a ≫ t = t') (g : U ⟶ T') (e : g ≫ t' = v)
    (h : u ≫ f = v) (x : Sec R t) :
    value r c g e h (Sec.pull a ha x) =
      value r c (g ≫ a) (by rw [Category.assoc,ha,e]) h x := by
  have e₀ : (g ≫ a) ≫ t = v := by rw [Category.assoc,ha,e]
  simpa only [Sec.pull_id] using value_natural r c e₀ h e h ha (Category.id_comp u)
    (Category.id_comp v) (Category.id_comp _).symm x

lemma change_natural (j : T' ⟶ T) (e : j ≫ t = t') (x : Sec R t) :
    changeSheet r c δ d t' (Sec.pull j e x) = Sec.pull j e (changeSheet r c δ d t x) := by
  apply (universal r c t').injective
  rw [universal_apply,universal_apply,value_change,value_pull,value_pull,value_change]

def deck : R ⟶ R :=
  homOfSec (changeSheet r c δ d) (change_natural r c δ d)

lemma value_deck (g : U ⟶ T) (e : g ≫ t = v) (h : u ≫ f = v) (x : Sec R t) :
    value r c g e h (Sec.map (deck r c δ d) x) =
      value r c g e (u := u ≫ δ) (by rw [Category.assoc,d,h]) x := by
  rw [deck,map_homOfSec,value_change]

end Restriction
end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.Restriction.deck
#print axioms ECPoints.Global.CyclotomicVariety.Restriction.value_deck
