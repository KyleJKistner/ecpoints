import Bridge.PrimeMarkedSupport
import Bridge.PrimeOldSources

/-!
# The arithmetic Frobenius cup at a marked rational prime

The established scalar evaluates Kummer on the left positively.
The archived marked formula has arithmetic degree on the left.
We calculate both orientations and exhibit the explicit coboundary
correcting the sign, without rescaling the public invariant.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open ECPoints.Global.Kummer Selmer.Bar
variable (e : Embeddings) (M : Marks s) (hp : p ∈ s) (odd : 2 < p.val) [Fintype s]

def primeUnit (q : Nat.Primes) : Bottomˣ :=
  Units.mk0 (q.val : Bottom) (Nat.cast_ne_zero.mpr q.property.ne_zero)

theorem ord_resPrime (v : FinPlace Bottom) :
    v.ord ((Place.fin v).algebraUnits (primeUnit v.resPrime)) = 1 := by
  have he : v.e = 1 := (mul_eq_one.mp (v.deg_one finrank_QBot)).1
  have hs := v.step_pow_e
  rw [he,pow_one] at hs
  rw [v.ord_eq_iff,Place.coe_algebraUnits,Place.norm_algebraMap,Place.abv_fin,zpow_neg,
    zpow_one,hs]
  exact v.abv_resPrime

theorem degree (q : Nat.Primes) (g : localGal Bottom (e q)) :
    (localDegreeMod Bottom (e q) p g).toAdd = (reading p q).ψ g.val := by
  have h := localDegree_pow Bottom (e q) g
  rw [resDeg_bot,pow_one] at h
  exact congrArg (fun x : Multiplicative ZHat => ZHat.mod p.val x.toAdd) h

def kummer (p q : Nat.Primes) (g : GQp q) :=
  Kummer.cocycle p.val (primeUnit q) (atQ q (e q) g)

theorem kummer_lc (p q : Nat.Primes) : LC₁ (𝓝) (kummer e p q) :=
  fun _ => (atQ_continuous q (e q)).continuousAt (Kummer.lc p.val (primeUnit q) _)

omit [Fintype s] in
theorem kummer_mul (q : Nat.Primes) (g h : GQp q) :
    kummer e p q (g*h) =
      character hp (loc e s q g) * kummer e p q h + kummer e p q g := by
  unfold kummer
  rw [map_mul]
  let r := atQ q (e q)
  have eq := congrFun (congrFun (Kummer.closed p.val (primeUnit q)) (r g)) (r h)
  simp only [s1,Pi.zero_apply] at eq
  change Kummer.cocycle p.val (primeUnit q) (r g * r h) = tateLine Bottom p (r g) *
    Kummer.cocycle p.val (primeUnit q) (r h) + Kummer.cocycle p.val (primeUnit q) (r g)
  linear_combination -eq

theorem forward (v : s) : (normalized e M hp odd).inv v
    (fun g h => kummer e p v.val g * (reading p v.val).ψ h) = 1 := by
  let w := finPlace Bottom (e v.val)
  obtain ⟨y,hy,_,test⟩ := DegreeTest.exists_test (F := Bottom) odd (Set.finite_singleton w)
  have h1 (g : GQp v.val) : (y (atQ v.val (e v.val) g)).toAdd = (reading p v.val).ψ g := by
    let a : localGal Bottom (e v.val) := ⟨g,by rw [localGal_bot]; trivial⟩
    have hd := DFunLike.congr_fun (test _ (e v.val) (Set.mem_singleton _)) a
    exact (congrArg Multiplicative.toAdd hd).trans (degree e _ a)
  let a := primeUnit v.val
  let z := Cyclic.cup y hy a
  have norm : z.val 1 1 = 0 := by
    change Kummer.cocycle p.val a 1 * (y 1).toAdd = 0
    rw [map_one]; exact mul_zero _
  have he := global_value e M hp odd v z norm
  have ev := Cyclic.evaluate_pointAt y hy odd (S := {w}) test ⟨w,Set.mem_singleton _⟩ a
  have hr : w.resPrime = v.val := Subtype.ext (resPrime_finPlace Bottom (e v.val))
  have ord : w.ord ((Place.fin w).algebraUnits a) = 1 :=
    (congrArg (fun q => w.ord ((Place.fin w).algebraUnits (primeUnit q))) hr.symm).trans
      (ord_resPrime w)
  refine Eq.trans ?_ (he.trans (ev.trans ((congrArg (Int.cast : ℤ → ZMod p) ord).trans
    Int.cast_one)))
  exact congrArg ((normalized e M hp odd).inv v)
    (funext₂ fun g h => congrArg (kummer e p v.val g * ·) (h1 h).symm)

theorem reverse_negative (v : s) (triv : ∀ g, character hp (loc e s v.val g) = 1) :
    (normalized e M hp odd).inv v
      (fun g h => (reading p v.val).ψ g * (-kummer e p v.val h)) = 1 := by
  let x := kummer e p v.val
  let y := (reading p v.val).ψ
  let b := fun g => x g * y g
  have hb : LC₁ (𝓝) b := by
    intro g
    exact ((kummer_lc e p v.val g).and (reading_lc p v.val g)).mono
      fun _ h => congrArg₂ (· * ·) h.1 h.2
  have h₀ := (normalized e M hp odd).boundary v b hb
  have he : (fun g h => y g * (-x h)) - (fun g h => x g * y h) =
      s1 ((character hp).comp ((sites e M).loc v)) b := by
    funext g h
    have hx : x (g*h) = x h + x g := by
      unfold x
      rw [kummer_mul e hp,triv,one_mul]
    have hy : y (g*h) = y g + y h := (reading p v.val).add g h
    change _ = character hp (loc e s v.val g) * (x h * y h) -
      x (g*h) * y (g*h) + x g * y g
    rw [triv,hx,hy]
    simp only [Pi.sub_apply]
    ring
  rw [← he,map_sub,sub_eq_zero] at h₀
  exact h₀.trans (forward e M hp odd v)

theorem reverse (v : s) (triv : ∀ g, character hp (loc e s v.val g) = 1) :
    (normalized e M hp odd).inv v
      (fun g h => (reading p v.val).ψ g * kummer e p v.val h) = -1 := by
  have h := reverse_negative e M hp odd v triv
  simp only [mul_neg] at h
  exact neg_eq_iff_eq_neg.mp ((map_neg ((normalized e M hp odd).inv v)
    (fun g h => (reading p v.val).ψ g * kummer e p v.val h)).symm.trans h)

end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.forward
