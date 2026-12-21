import Bridge.GoodReduction

/-!
# A finite torsion set at bounded Galois exponent

At two good primes Frobenius-power fixed points have finite reductions.
The product of the reduction maps detects every torsion point, including
torsion at the residue characteristics. We need only a bound on the
exponent of the Galois action, with no bound on the degree of the field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ECPoints.Reduction
open OAI.NumberTheory.RankCircuits.XL Reef North
open Filter WeierstrassCurve

section
variable {M N U : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U]
  {q r : Nat.Primes} (f : M →+ N) (b : M →+ U)

def Detects (q : Nat.Primes) (f : M →+ N) : Prop :=
  ∀ x, ∀ n : ℕ, ¬q.val ∣ n → n • x = 0 → f x = 0 → x = 0

theorem joint_zero (hne : q ≠ r) (hf : Detects q f) (hb : Detects r b)
    {x : M} (hx : IsOfFinAddOrder x) (h₁ : f x = 0) (h₂ : b x = 0) : x = 0 := by
  obtain ⟨n,hn,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have hnq : ¬r.val ∣ q.val := by
    intro h
    exact hne (Subtype.ext (((Nat.prime_dvd_prime_iff_eq r.property q.property).mp h).symm))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : q.val ∣ n
    · obtain ⟨m,rfl⟩ := h
      have h0 := Nat.pos_of_mul_pos_left hn
      have hlt : m < q.val * m := lt_mul_of_one_lt_left h0 q.property.one_lt
      apply ih m hlt h0
      apply hb _ q.val hnq
      · rwa [← mul_smul]
      · rw [map_nsmul,h₂,smul_zero]
    exact hf x n h ht h₁

theorem joint_inj (hne : q ≠ r) (hf : Detects q f) (hb : Detects r b)
    {S : Set M} (hS : ∀ x ∈ S, IsOfFinAddOrder x) :
    Set.InjOn (fun x => (f x,b x)) S := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  apply joint_zero f b hne hf hb
  · rw [sub_eq_add_neg]
    exact (hS x hx).add (hS y hy).neg
  · rw [map_sub,sub_eq_zero]
    exact congrArg Prod.fst he
  · rw [map_sub,sub_eq_zero]
    exact congrArg Prod.snd he

end

variable (E : WeierstrassCurve ℚ) (d : ℕ)

def bounded : Set (geometric E) :=
  {P | IsOfFinAddOrder P ∧ ∀ g : GQ, onPoints E (g^d) P = P}

theorem on_one (P : geometric E) : onPoints E 1 P = P := Pt.act_id P

theorem on_mul (g h : GQ) (P : geometric E) :
    onPoints E (g*h) P = onPoints E g (onPoints E h P) :=
  (Pt.act_act (h : QB →+* QB) P (g : QB →+* QB)).symm

variable {E} {q : Nat.Primes} {W : WeierstrassCurve ℤ_[q]}

theorem image_finite (hd : 0 < d) (f : geometric E →+ Pt (isle W))
    (h : ∀ P, f (onPoints E (loc q (frob q)) P) = Island.fr (shoal W) (kL q) (f P)) :
    (f '' bounded E d).Finite := by
  refine (finite_xy (isle W) (field_finite (kL q)
    (one_lt_pow₀ q.property.one_lt hd.ne'))).subset ?_
  rintro _ ⟨P,hP,rfl⟩
  let g := loc q (frob q)
  have step (i : ℕ) :
      (f (onPoints E (g^i) P)).x = (f P).x^(q.val^i) ∧
      (f (onPoints E (g^i) P)).y = (f P).y^(q.val^i) := by
    induction i with
    | zero => simp [on_one]
    | succ i ih =>
      rw [pow_succ', on_mul, h, Island.x_fr, Island.y_fr, ih.1,ih.2,pow_succ,
        pow_mul,pow_mul]
      exact ⟨rfl,rfl⟩
  have hh := step d
  rw [hP.2 g] at hh
  exact ⟨hh.1.symm,hh.2.symm⟩

variable (E) [E.IsElliptic]

theorem finite_bound (hd : 0 < d) : (bounded E d).Finite := by
  obtain ⟨A,hA,_⟩ := Pier.exists_atlas E
  have good : ∀ᶠ s : Nat.Primes in cofinite, ∃ W : WeierstrassCurve ℤ_[s],
      Hosts E W ∧ (shoal W).IsElliptic := by
    filter_upwards [A.often] with s hs
    obtain ⟨W,hh,_,t⟩ := hA s
    refine ⟨W,hh,?_⟩
    rcases t with ⟨he,_⟩ | ⟨_,_,hn,_⟩ | ⟨_,hn,_⟩
    · exact he
    · exact (hn hs).elim
    · exact (hn hs).elim
  obtain ⟨r,V,hr,hV⟩ := good.exists
  obtain ⟨s,⟨U,hs,hU⟩,hne⟩ := (good.and (eventually_cofinite_ne r)).exists
  obtain ⟨f,hf,tf⟩ := reduce_frob hs
  obtain ⟨b,hb,tb⟩ := reduce_frob hr
  refine Set.Finite.of_injOn ?_
    (joint_inj f b hne hf hb (S := bounded E d) (fun _ h => h.1))
    ((image_finite d hd f tf).prod (image_finite d hd b tb))
  exact fun x hx => ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩

end ECPoints.Reduction

#print axioms ECPoints.Reduction.finite_bound
