import Bridge.HaarFiniteCost
/-!
# An exact parameterization of all bounded characters

The parameterization includes nonsurjections. It is a finite disjoint
union over wild choices. Each fiber is the full tame population with a
rescaled cutoff. The weight of the fiber is its actual cardinality.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}

variable {p : Nat.Primes} {n : ℕ}

abbrev Coordinates (p : Nat.Primes) (n : ℕ) (G : Type) [CommGroup G] [Fintype G]
    (X : ℝ) :=
  Σ w : Choices p n G, Sample G {p} (X / (cost w : ℝ))

theorem combine_bounded (x : Coordinates p n G X) : Bounded (combine x.1 x.2) X := by
  have hc := cost_pos x.1
  have ht := sample_pos x.2
  refine ⟨combine_lc x.1 x.2,_,(combine_admits x.1 x.2 (Nat.mul_pos hc ht)).mpr
    (dvd_refl _),?_⟩
  rw [Nat.cast_mul,mul_comm]
  exact (le_div_iff₀ (cost_real_pos x.1)).mp (sample_le x.2)

def realize (x : Coordinates p n G X) : Characters G X :=
  ⟨combine x.1 x.2,combine_bounded x⟩

theorem realize_injective : Injective (realize (G := G) (X := X) (p := p) (n := n)) := by
  rintro ⟨w,x⟩ ⟨v,y⟩ h
  have hf : combine w x = combine v y := congrArg (fun f : Characters G X => f.val) h
  have e : w = v := by
    apply MonoidHom.ext
    intro u
    obtain ⟨i,hi,rfl⟩ := Wild.onto p n u
    change wild w (loc p i) = wild v (loc p i)
    rw [← combine_wild w x i hi,← combine_wild v y i hi,hf]
  subst v
  have ha : assemble x = assemble y := mul_left_cancel hf
  exact congrArg (Sigma.mk w) (assemble_ext x fun q => congrArg (fun f => read f q) ha)

theorem sample_from_choice (p : Nat.Primes) (hG : IsPGroup p.val G)
    (f : Characters G X) (w : Choices p n G)
    (hw : ∀ i ∈ inertia p, wild w (loc p i) = f.val (loc p i)) :
    ∃ x : Sample G {p} (X / (cost w : ℝ)), combine w x = f.val := by
  let lc := f.property.1
  have h : (modulus p f.val lc : ℝ) ≤ X / (cost w : ℝ) := by
    obtain ⟨m,hm,hx⟩ := f.property.2
    have hdiv : cost w * modulus p f.val lc ∣ m :=
      ((modulus_coprime p f.val lc).pow_left _).mul_dvd_of_dvd_of_dvd
        (cost_dvd hm hw) (modulus_dvd p f.val lc hm)
    rw [le_div_iff₀ (cost_real_pos w),mul_comm,← Nat.cast_mul]
    exact le_trans (Nat.cast_le.mpr (Nat.le_of_dvd hm.1 hdiv)) hx
  let x := extract p f.val lc hG h
  refine ⟨x,Patching.determined _ f.val (combine_lc w x) lc ?_⟩
  intro q i hi
  by_cases hq : q = p
  · subst q
    exact (combine_wild w x i hi).trans (hw i hi)
  · rw [combine_tame w x hq i hi]
    exact same_on_inertia p q hq hG (assemble_lc x) lc
      (extract_read p f.val lc hG h hq) i hi

theorem realize_surjective (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (hn : 0 < n)
    (exp : ∀ a : G, a ^ (p.val^n) = 1) :
    Surjective (realize (G := G) (X := X) (p := p) (n := n)) := by
  intro f
  obtain ⟨w,hw,_⟩ := Wild.factor p n hp hn exp f.val f.property.1
  obtain ⟨x,hx⟩ := sample_from_choice p hG f w hw
  exact ⟨⟨w,x⟩,Subtype.ext hx⟩

def coordinateEquiv (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (hn : 0 < n)
    (exp : ∀ a : G, a ^ (p.val^n) = 1) (X : ℝ) :
    Coordinates p n G X ≃ Characters G X :=
  Equiv.ofBijective realize ⟨realize_injective,realize_surjective hp hG hn exp⟩

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.coordinateEquiv
