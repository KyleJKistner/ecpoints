import MRField.Release.Selmer.WeilLocalScalar

/-!
# Corestriction on locally constant scalar cochains

Use the induced neighbourhood filters on the splitting subgroup. A
finite quotient killing the character supplies continuous coset data.
The correction terms in corestriction are continuous even though the
primitive is given only on the subgroup.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl

variable {R G S I : Type*} [CommRing R] [Group G] [CommRing S]
  {N : G → Filter G} {π : R} {χ : G →* R} {D : Subgroup G}

def induced (N : G → Filter G) (D : Subgroup G) (g : D) : Filter D :=
  Filter.comap Subtype.val (N g.val)

section Quotient
variable [Group I] (q : G →* I) (onto : Function.Surjective q)

def cosets : Active.Chart q.ker I where
  move := {
    toFun g := Equiv.mulLeft (q g)
    map_one' := by ext i; change q 1 * i = i; rw [map_one,one_mul]
    map_mul' := by
      intro g h
      ext i
      change q (g*h) * i = q g * (q h * i)
      rw [map_mul,mul_assoc] }
  rep := Function.surjInv onto
  inside g i := by
    change q ((Function.surjInv onto (q g * i))⁻¹ * g * Function.surjInv onto i) = 1
    rw [map_mul,map_mul,map_inv,Function.surjInv_eq onto,Function.surjInv_eq onto,mul_assoc,inv_mul_cancel]

theorem move_lc (hq : LC₁ N q) : LC₁ N (cosets q onto).move := by
  intro g
  exact (hq g).mono fun _ e => congrArg Equiv.mulLeft e

end Quotient

variable (B : Base π χ N) (X : Active.Chart D I)
  (move : LC₁ N X.move)

include B move in
theorem cut_continuous (i : I) (g : G) :
    Tendsto (fun a => (⟨X.cut a i,X.inside a i⟩ : D))
      (N g) (induced N D ⟨X.cut g i,X.inside g i⟩) := by
  apply tendsto_comap_iff.mpr
  intro U hU
  obtain ⟨P,hP,Q,hQ,pq⟩ := B.mul ((X.rep (X.move g i))⁻¹ * g) (X.rep i) _ hU
  obtain ⟨A,hA,C,hC,ac⟩ := B.mul (X.rep (X.move g i))⁻¹ g _ hP
  apply mem_of_superset (inter_mem (move g) hC)
  intro a ha
  change (X.rep (X.move a i))⁻¹ * a * X.rep i ∈ U
  rw [show X.move a = X.move g from ha.1]
  exact pq _ (ac _ (B.point _ hA) _ ha.2) _ (B.point _ hQ)

def extend (b : D → S) (g : G) : S := by
  classical
  exact if hg : g ∈ D then b ⟨g,hg⟩ else 0

theorem extend_apply (b : D → S) (g : G) (hg : g ∈ D) :
    extend b g = b ⟨g,hg⟩ := by simp [extend,hg]

include B move in
theorem correcting_lc {ψ : G →* S} {c : G → G → S} {b : D → S}
    (hc : LC₂ N c) (hb : LC₁ (induced N D) b) (i : I) :
    LC₁ N (X.correcting ψ c (extend b) i) := by
  intro g
  let x : D := ⟨X.cut g i,X.inside g i⟩
  have cut := cut_continuous B X move i g
  obtain ⟨U,hU,V,hV,uv⟩ := hc g (X.rep i)
  obtain ⟨P,hP,Q,hQ,pq⟩ := hc (X.rep (X.move g i)) x.val
  have left : ∀ᶠ a in N g, c a (X.rep i) = c g (X.rep i) :=
    mem_of_superset hU fun a ha => uv a ha _ (B.point _ hV)
  have right : ∀ᶠ a in N g, c (X.rep (X.move g i)) (X.cut a i) =
      c (X.rep (X.move g i)) (X.cut g i) :=
    mem_of_superset (tendsto_comap_iff.mp cut hQ) fun _ ha => pq _ (B.point _ hP) _ ha
  apply ((left.and right).and ((move g).and (cut.eventually (hb x)))).mono
  rintro a ⟨⟨hl,hr⟩,hm,he⟩
  unfold Active.Chart.correcting
  rw [extend_apply b (X.cut a i) (X.inside a i),extend_apply b (X.cut g i) (X.inside g i),
    hl,hm,hr,show b ⟨X.cut a i,X.inside a i⟩ = b ⟨X.cut g i,X.inside g i⟩ from he]

variable [Fintype I]

include B move in
/-- Corestriction from the actual subgroup with its induced topology.
The output class is multiplied by the size of the coset space. -/
theorem transfer {ψ : G →* S} {c : G → G → S} (hc : LC₂ N c)
    (closed : s2 ψ c = 0) {b : D → S} (hb : LC₁ (induced N D) b)
    (eq : s1 (ψ.comp D.subtype) b = fun g h => c g.val h.val) :
    ∃ a, LC₁ N a ∧ s1 ψ a = (Fintype.card I : S) • c := by
  refine ⟨X.transfer ψ c (extend b),?_,X.transfer_d ψ c (extend b) closed ?_⟩
  · have e : X.transfer ψ c (extend b) = ∑ i, X.correcting ψ c (extend b) i :=
      funext fun _ => (Finset.sum_apply ..).symm
    rw [e]
    exact (c1 S S N).sum_mem (fun i _ => correcting_lc B X move hc hb i)
  · intro a ha d hd
    rw [s1,extend_apply _ _ hd,extend_apply _ _ (D.mul_mem ha hd),extend_apply _ _ ha]
    exact congrFun (congrFun eq ⟨a,ha⟩) ⟨d,hd⟩

omit [Fintype I] [Group G] in
theorem reduce_lc (ρ : R →+* S) {l : ℕ} (kill : ρ (π ^ l) = 0)
    {z : G → G → R} (hz : z ∈ adic₂ π N) :
    LC₂ N (fun g h => ρ (z g h)) := by
  intro g h
  obtain ⟨P,hP,Q,hQ,pq⟩ := hz g h l
  refine ⟨P,hP,Q,hQ,?_⟩
  intro a ha b hb
  obtain ⟨t,ht⟩ := pq a ha b hb
  rw [← sub_eq_zero,← map_sub,ht,map_mul,kill,zero_mul]

include B move in
/-- Transfer first at a finite level, then divide the lifted defect
integrally. Cofinality only requires the two displayed kernel bounds. -/
theorem transfer_divisible [IsDomain R] (nz : π ≠ 0) (m : ℕ)
    (z : cycles₂ π χ N) (ρ : R →+* S) (onto : Function.Surjective ρ)
    {l : ℕ} (kill : ρ (π ^ l) = 0) (ker : ∀ x, ρ x = 0 → π ^ m ∣ x)
    {b : D → S} (hb : LC₁ (induced N D) b)
    (eq : s1 ((ρ.toMonoidHom.comp χ).comp D.subtype) b =
      fun g h => ρ (z.val g.val h.val)) :
    ∃ w : H₂ π χ N, (boundaries₂ π χ N).mkQ ((Fintype.card I : R) • z) = π ^ m • w := by
  have closed : s2 (ρ.toMonoidHom.comp χ) (fun g h => ρ (z.val g h)) = 0 := by
    have hz : s2 χ z.val = 0 := z.property.2
    funext g h i
    have e := congrArg ρ (congrFun (congrFun (congrFun hz g) h) i)
    simpa only [s2,Boundary.d₂,map_sub,map_mul,map_add,Pi.zero_apply,map_zero,
      MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe] using! e
  obtain ⟨a,ha,da⟩ := transfer B X move (reduce_lc ρ kill z.property.1) closed hb eq
  refine divisible B nz m _ ρ onto ker a ha ?_
  rw [da]
  funext g h
  change (Fintype.card I : S) * ρ (z.val g h) = ρ ((Fintype.card I : R) * z.val g h)
  rw [map_mul,map_natCast]

end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.cosets
#print axioms Selmer.WeilLocal.move_lc
#print axioms Selmer.WeilLocal.cut_continuous
#print axioms Selmer.WeilLocal.transfer
#print axioms Selmer.WeilLocal.transfer_divisible
