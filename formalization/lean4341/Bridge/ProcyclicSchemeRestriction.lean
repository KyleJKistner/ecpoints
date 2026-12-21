import Bridge.ProcyclicSchemeDeck
import Bridge.ProcyclicSchemeSheets
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Split

/-!
# Simultaneous permutation coordinates for the full Weil restriction

A single choice of labels over the algebraic numbers determines the
coordinates above every local embedding. Galois acts by pullback along
the inverse permutation, while the deck morphism gives forward rotation.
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
open OAI.NumberTheory.RankCircuits.XL North Reef
open scoped Fin.CommRing

variable {p : Nat.Primes} {α : Additive North.GQ →+ Fin p.val}

section Sections
variable (A : AGp (Sp ℚ)) (K : Type) [Field K] [CharZero K]

abbrev fibre := Sec A (Sp.map (algebraMap ℚ K))

variable {K} {H : Type} [Field H] [CharZero H]

def change (b : K →ₐ[ℚ] H) : fibre A K →+ fibre A H :=
  Sec.pull (Sp.map b.toRingHom)
    (by rw [← Sp.map_comp]; exact congrArg Sp.map b.comp_algebraMap)

end Sections

namespace Restriction
variable {Y : Labels p α}
  {R A : AGp (Sp ℚ)} {G : AGp (Sp Y.L)}
  (r : WeilRes Y.base R G) (c : AGp.Cart Y.base G A)
  {K H : Type} [Field K] [Field H] [CharZero K] [CharZero H]
  (j : North.QB →+* K) (j' : North.QB →+* H)

def coordinates : fibre R K ≃+ (Fin p.val → fibre A K) :=
  let e : fibre R K →+ (Fin p.val → fibre A K) :=
    AddMonoidHom.pi fun i => value r c (𝟙 _) (Category.id_comp _) (Y.over_sheet j i)
  AddEquiv.ofBijective e (by
    have h := r.bijective_sheets (Y.sheets j)
      (fun i => (Category.id_comp _).trans (Y.over_sheet j i).symm)
    have k := Function.Bijective.piMap fun i =>
      (Sec.cart c (Y.over_sheet j i)).bijective
    exact k.comp h)

lemma coordinates_apply (x : fibre R K) (i : Fin p.val) :
    coordinates r c j x i =
      value r c (𝟙 _) (Category.id_comp _) (Y.over_sheet j i) x := rfl


lemma coordinates_natural (b : K →ₐ[ℚ] H) (g : North.GQ) (h : ∀ x, b (j x) = j' (g x))
    (x : fibre R K) (i : Fin p.val) :
    coordinates r c j' (change R b x) i =
      change A b (coordinates r c j x (i - α (.ofMul g))) := by
  have he : Sp.map b.toRingHom ≫ Sp.map (algebraMap ℚ K) = Sp.map (algebraMap ℚ H) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map b.comp_algebraMap
  exact value_natural r c (Category.id_comp _) (Y.over_sheet j _)
    (Category.id_comp _) (Y.over_sheet j' i) he (Y.transport j j' _ g h _) he
    ((Category.id_comp _).trans (Category.comp_id _).symm) x

lemma value_congr {T : Scheme.{0}} {t : T ⟶ Sp ℚ} {u u' : T ⟶ Sp Y.L}
    (h : u ≫ Y.base = t) (h' : u' ≫ Y.base = t) (e : u = u') (x : Sec R t) :
    value r c (𝟙 _) (Category.id_comp _) h x =
      value r c (𝟙 _) (Category.id_comp _) h' x := by subst u'; rfl

abbrev shift := deck r c Y.deck Y.deck_over

lemma coordinates_shift (x : fibre R K) (i : Fin p.val) :
    coordinates r c j (Sec.map (shift r c) x) i = coordinates r c j x (i+1) := by
  rw [coordinates_apply,coordinates_apply,shift,value_deck]
  exact value_congr r c _ _ (Y.deck_step j i) x

end Restriction
end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.Restriction.coordinates
#print axioms ECPoints.Global.CyclotomicVariety.Restriction.coordinates_natural
#print axioms ECPoints.Global.CyclotomicVariety.Restriction.coordinates_shift
