import Selmer.OldContinuousBasis

/-!
# Descent of residual Selmer cocycles at silent new places

A continuous crossed homomorphism is zero on the kernel of the group
projection once new inertia generates the kernel topologically and
the local classes there are principal. The proof uses an open normal
subgroup on which both the action and the crossed homomorphism vanish.
It works before any finite quotient is chosen.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.OldContinuous
open Filter Boundary ContinuousFibre ResidualSplitting ResidualRows Bar Primitive

section Groups
variable {Γ S k V : Type*} [Group Γ] [Field k] [AddCommGroup V] [Module k V]
    {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {L₀ : Γ →* Module.End k V} (G : Diagram A L₀ N O)
    {Λ S' : Type*} [Group Λ] {A' : Sites Λ S'} {N' : Λ → Filter Λ}
    {O' : ∀ v, A'.D v → Filter (A'.D v)} {L' : Λ →* Module.End k V}
    (J : Diagram A' L' N' O') (π : Λ →* Γ)

/-- Group, topology and local positive-image comparisons for dropping
the added places. Generation is tested on open normal subgroups, so
no algebraic generation of the full profinite kernel is required. -/
structure Descent (G : Diagram A L₀ N O) (J : Diagram A' L' N' O') (π : Λ →* Γ) where
  onto : Function.Surjective π
  opened : ∀ g U, U ∈ N' g → π '' U ∈ N (π g)
  compatible : ∀ g, L' g = L₀ (π g)
  added : Set S'
  lost : ∀ v ∈ added, ∀ g ∈ A'.inertia v, π (A'.loc v g) = 1
  silent : ∀ v ∈ added, (J.pos v).u1 = ⊥
  generated : ∀ U : Subgroup Λ, U.Normal → (U : Set Λ) ∈ N' 1 →
    (∀ v ∈ added, ∀ g ∈ A'.inertia v, A'.loc v g ∈ U) → π.ker ≤ U
  site : S → S'
  localMap : ∀ v, A'.D (site v) →* A.D v
  square : ∀ v g, π (A'.loc (site v) g) = A.loc v (localMap v g)
  reflect : ∀ v (x : A.D v → V), x ∘ localMap v ∈ (J.pos (site v)).u1 → x ∈ (G.pos v).u1

namespace Descent

theorem reflect_of_pull {X Y : Type*} (r : Y → X) (onto : Function.Surjective r)
    {U : Submodule k (X → V)} {T : Submodule k (Y → V)}
    (pull : ∀ y ∈ T, ∃ x ∈ U, x ∘ r = y) (x : X → V) (h : x ∘ r ∈ T) : x ∈ U := by
  obtain ⟨z,hz,e⟩ := pull _ h
  have he : z = x := funext fun i => by
    obtain ⟨j,rfl⟩ := onto i
    exact congrFun e j
  exact he ▸ hz

variable {G J π} (D : Descent G J π) (z : selmerCycles J)

theorem cocycle (g h : Λ) : z.val (g*h) = z.val g + L' g (z.val h) := by
  have e := congrFun (congrFun z.property.2.1 g) h
  change L' g (z.val h) - z.val (g*h) + z.val g = 0 at e
  exact sub_eq_zero.mp (by rw [← neg_eq_zero,← e]; abel)

theorem at_one : z.val 1 = 0 := by
  have e := cocycle z 1 1
  rw [one_mul,map_one,Module.End.one_apply] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

/-- Kernel of the affine action encoded by the cocycle. -/
def invisible : Subgroup Λ where
  carrier := {g | L' g = 1 ∧ z.val g = 0}
  one_mem' := ⟨map_one _,at_one z⟩
  mul_mem' := by
    rintro a b ⟨ha,ua⟩ ⟨hb,ub⟩
    exact ⟨by rw [map_mul,ha,hb,one_mul], by rw [cocycle,ua,ub,map_zero,zero_add]⟩
  inv_mem' := by
    rintro a ⟨ha,ua⟩
    have h : L' a⁻¹ * L' a = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    rw [ha,mul_one] at h
    refine ⟨h,?_⟩
    have e := cocycle z a⁻¹ a
    rw [inv_mul_cancel,at_one,ua,map_zero,add_zero] at e
    exact e.symm

theorem invisible_normal : (invisible z).Normal where
  conj_mem := by
    intro n hn g
    obtain ⟨h,e⟩ := (show L' n = 1 ∧ z.val n = 0 from hn)
    change L' (g*n*g⁻¹) = 1 ∧ z.val (g*n*g⁻¹) = 0
    constructor
    · rw [map_mul,map_mul,h,mul_one,← map_mul,mul_inv_cancel,map_one]
    · rw [cocycle,cocycle,e,map_zero,add_zero,map_mul,h,mul_one,← cocycle,mul_inv_cancel,at_one]

theorem invisible_open : (invisible z : Set Λ) ∈ N' 1 := by
  exact ((J.act 1).and (z.property.1 1)).mono fun _ h =>
    ⟨h.1.trans (map_one _),h.2.trans (at_one z)⟩

include D in
theorem trivial (g : Λ) (hg : π g = 1) : z.val g = 0 := by
  have hz (v : S') (hv : v ∈ D.added) (a : A'.D v) (ha : a ∈ A'.inertia v) :
      A'.loc v a ∈ invisible z := by
    have he : L' (A'.loc v a) = 1 := by rw [D.compatible,D.lost v hv a ha,map_one]
    obtain ⟨u,hu,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp (z.property.2.2 v)
    rw [D.silent v hv] at hu
    rw [(Submodule.mem_bot k).mp hu,zero_add] at e
    refine ⟨he,?_⟩
    have r := congrFun e a
    change L' (A'.loc v a) w - w = z.val (A'.loc v a) at r
    rw [he,Module.End.one_apply,sub_self] at r
    exact r.symm
  exact (D.generated (invisible z) (invisible_normal z) (invisible_open z) hz
    (MonoidHom.mem_ker.mpr hg)).2

include D in
theorem constant_fibres (a b : Λ) (h : π a = π b) : z.val a = z.val b := by
  have e := cocycle z a (a⁻¹*b)
  have h1 : π (a⁻¹*b) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
  rw [mul_inv_cancel_left,trivial D z _ h1,map_zero,add_zero] at e
  exact e.symm

include D in
theorem descend : ∃ x : selmerCycles G, ∀ g, x.val (π g) = z.val g := by
  choose s hs using D.onto
  let x := z.val ∘ s
  have pull (g : Λ) : x (π g) = z.val g := constant_fibres D z _ _ (hs (π g))
  refine ⟨⟨x,?_,?_,?_⟩,pull⟩
  · intro g
    obtain ⟨a,rfl⟩ := D.onto g
    apply mem_of_superset (D.opened a _ (z.property.1 a))
    rintro _ ⟨b,hb,rfl⟩
    exact (pull b).trans ((show z.val b = z.val a from hb).trans (pull a).symm)
  · funext g h
    obtain ⟨a,rfl⟩ := D.onto g
    obtain ⟨b,rfl⟩ := D.onto h
    simp only [d1,← map_mul,pull,cocycle,D.compatible,Pi.zero_apply]
    abel
  · intro v
    let v' := D.site v
    obtain ⟨u,hu,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp (z.property.2.2 v')
    let y := x ∘ A.loc v - d0 (L₀.comp (A.loc v)) w
    have eq : y ∘ D.localMap v = u := by
      funext g
      have he := congrFun e g
      change u g + (L' (A'.loc (D.site v) g) w - w) = z.val (A'.loc (D.site v) g) at he
      change x (A.loc v (D.localMap v g)) - (L₀ (A.loc v (D.localMap v g)) w - w) = u g
      rw [← D.square,pull,← D.compatible,← he,add_sub_cancel_right]
    exact Submodule.mem_sup.mpr ⟨y,D.reflect v _ (eq.symm ▸ hu),
      _,⟨w,rfl⟩,sub_add_cancel _ _⟩

end Descent
end Groups

section Basis

variable {Γ S k V : Type*} [Group Γ] [Field k] [AddCommGroup V] [Module k V]
    {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {L₀ : Γ →* Module.End k V}

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {L : Γ →* Module.End R W} (F : Diagram A L N O) (G : Diagram A L₀ N O)
    [Fintype ι] [DecidableEq ι] {m : Ideal R} [m.IsMaximal] {n : ℕ} [Finite R]
    {ρ : R →+* k} {p : W →+ V} (low : ∀ v, LowTerms p (F.pos v) (G.pos v))
    (h : (ι → R) →ₗ[R] F.X) (one : Classes m F.differential₀ F.differential₁ h)
    (smul : ∀ a x, p (a • x) = ρ a • p x)
    (nil : m^n = ⊥) (projective : ∀ v, (F.pos v).Terms)
    (ker : ∀ x, p x = 0 ↔ x ∈ m • (⊤ : Submodule R W))
    (act : ∀ g x, p (L g x) = L₀ g (p x))
    (surj : Function.Surjective p) (onto : Function.Surjective ρ)
    (residue : m = RingHom.ker ρ) (compare : ∀ v, LocalComparison (G.pos v))
    {Λ S' : Type*} [Group Λ] {A' : Sites Λ S'} {N' : Λ → Filter Λ}
    {O' : ∀ v, A'.D v → Filter (A'.D v)} {L' : Λ →* Module.End k V}
    (J : Diagram A' L' N' O') (π : Λ →* Γ)
    (gl : (ι → k) →ₗ[k] (Λ → V))
    (agree : ∀ i g, gl (Pi.single i 1) g = p ((h (Pi.single i 1)).val.1 (π g)))
    (positives : ∀ v, PositiveTerms p m (F.pos v) (G.pos v))

include one smul nil projective ker act surj positives in
theorem span_global (x : selmerCycles G) :
    ∃ a w, x.val = d0 L₀ w + (columns F G low h a).val.1 := by
  obtain ⟨y,hy,he⟩ := lift_global G x
  obtain ⟨u,hu⟩ := (diagram_terms F G surj (fun x => (ker x).mp) positives).lift y
  change oneAdd A p u.val = y.val at hu
  have h₁ : (⟨_,reduce_one F G low u⟩ : G.X) = y := Subtype.ext hu
  have hz := (reduce_cycle F G low nil projective ker act u).mp (by rw [h₁,hy])
  obtain ⟨z,b,hb⟩ := one.span u hz
  have e := (one_zero_iff F nil projective ker _).mpr hb
  change oneAdd A p (u.val - (BarSymmetry.bottom A L z.val.1 z.val.2 + (h b).val)) = 0 at e
  rw [map_sub,sub_eq_zero,map_add,← columns_apply F G low h smul,bottom_map A act,hu] at e
  exact ⟨ρ ∘ b,p z.val.1, he.symm.trans (congrArg Prod.fst e)⟩

include low one smul nil projective ker act surj positives agree in
theorem span_inflated (D : Descent G J π) (z : selmerCycles J) :
    ∃ a w, z.val = d0 L' w + gl a := by
  obtain ⟨x,hx⟩ := D.descend z
  obtain ⟨a,w,e⟩ := span_global F G low h one smul nil projective ker act surj positives x
  refine ⟨a,w,?_⟩
  funext g
  rw [← hx,e,Pi.add_apply,Pi.add_apply,columns_inflated F G low h π gl agree,d0,d0,
    D.compatible]

include low one smul nil projective ker act surj onto residue compare positives agree in
theorem basis_descended (D : Descent G J π) (admissible : ∀ a, gl a ∈ selmerCycles J) :
    GlobalBasis J gl := by
  let z := gl.codRestrict (selmerCycles J) admissible
  let C := (classOfGlobal J) ∘ₗ z
  have inj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    obtain ⟨x,hx⟩ := (global_exact J (z a)).mp ha
    apply independent F G low h one smul nil projective ker act surj onto residue compare a x
    funext g
    obtain ⟨g,rfl⟩ := D.onto g
    rw [← columns_inflated F G low h π gl agree]
    change L₀ (π g) x - x = gl a g
    rw [← D.compatible]
    exact congrFun hx g
  have full : Function.Surjective C := by
    intro u
    obtain ⟨y,rfl⟩ := (LinearMap.range (globalBoundary J)).mkQ_surjective u
    obtain ⟨a,w,ha⟩ := span_inflated F G low h one smul nil projective ker act surj
      J π gl agree positives D y
    refine ⟨a,?_⟩
    change classOfGlobal J (z a) = classOfGlobal J y
    symm
    rw [← sub_eq_zero,← map_sub,global_exact]
    exact ⟨w,by change d0 L' w = y.val - gl a; rw [ha,add_sub_cancel_right]⟩
  exact ⟨LinearEquiv.ofBijective C ⟨inj,full⟩,fun a => ⟨z a,rfl,rfl⟩⟩

end Basis
end Selmer.OldContinuous

#print axioms Selmer.OldContinuous.Descent.descend
#print axioms Selmer.OldContinuous.span_global
#print axioms Selmer.OldContinuous.basis_descended
