import Selmer.LineConclusion
import Selmer.GlobalTorsion

/-!
# Residual descent with nonzero global invariants

The coefficient extension is the same one used for specialization.
There is no silent-place or fixed-vector vanishing hypothesis here.
A representative of a class killed by the coefficient inclusion becomes
the coboundary of z. Its obstruction to being principal downstairs is
the class of r z modulo r times the invariants.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line.Descent
open Primitive Filter Bar Boundary ContinuousFibre FibreSubgroup GlobalTorsion Duality

variable {R k V D G I : Type*} [CommRing R] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup D] [Module R D] [Group G]
    {f : R →+* k} {r : R} {L : G →* Module.End k V} {H : G →* Module.End R D}
    {N : G → Filter G} (X : Sequence f r L H)

def fixed {S W : Type*} [CommRing S] [AddCommGroup W] [Module S W]
    (J : G →* Module.End S W) : Submodule S W where
  carrier := {w | ∀ g, J g w = w}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun _ _ hx g => by rw [map_smul,hx g]

def multiply (H : G →* Module.End R D) (r : R) : fixed H →ₗ[R] fixed H :=
  r • LinearMap.id

abbrev residue (H : G →* Module.End R D) (r : R) :=
  fixed H ⧸ LinearMap.range (multiply H r)

include X in
theorem torsion_card : Nat.card (LinearMap.ker (multiply H r)) = Nat.card (fixed L) := by
  let u : fixed L → LinearMap.ker (multiply H r) := fun v =>
    ⟨⟨X.i v.val,fun g => (X.equivariant g _).symm.trans (congrArg X.i (v.property g))⟩,
      Subtype.ext (X.killed v.val)⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective u
  constructor
  · exact fun _ _ h => Subtype.ext (X.injective (congrArg (fun x => x.val.val) h))
  · intro w
    have e : r • w.val.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp w.property)
    obtain ⟨v,hv⟩ := (X.exactness _).mp e
    have h : v ∈ fixed L := by
      intro g
      apply X.injective
      rw [X.equivariant,hv,w.val.property g]
    exact ⟨⟨v,h⟩,Subtype.ext (Subtype.ext hv)⟩

include X in
theorem residue_card [Finite (fixed H)] : Nat.card (residue H r) = Nat.card (fixed L) := by
  let a := multiply H r
  have rank : Nat.card (fixed H) = Nat.card (LinearMap.ker a) * Nat.card (LinearMap.range a) := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker a),
      Nat.card_congr a.quotKerEquivRange.toEquiv]
  rw [← torsion_card X]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := LinearMap.range a))
  change Nat.card (LinearMap.range a) * Nat.card (fixed H ⧸ LinearMap.range a) = _
  rw [← Submodule.card_eq_card_quotient_mul_card,rank,mul_comm]

def Presents (N : G → Filter G) (x : H1 L N) (u : fixed H) : Prop :=
  ∃ (z : D) (a : cycles L N), r • z = u.val ∧ d0 H z = X.i ∘ a.val ∧
    (boundaries L N).mkQ a = x

theorem source (x : (X.mapH N).ker) : ∃ u, Presents X N x.val u := by
  have eq := x.property
  change X.mapH N x.val = 0 at eq
  obtain ⟨a,ha⟩ := (boundaries L N).mkQ_surjective x.val
  rw [← ha,X.mapH_mk,class_zero] at eq
  obtain ⟨z,hz⟩ := eq
  have h : r • z ∈ fixed H := by
    intro g
    rw [map_smul,← sub_eq_zero,← smul_sub]
    change r • d0 H z g = 0
    rw [hz]
    exact X.killed _
  exact ⟨⟨_,h⟩,z,a,rfl,hz,ha⟩

theorem target (act : Orbits H N) (u : fixed H) :
    ∃ x : (X.mapH N).ker, Presents X N x.val u := by
  obtain ⟨z,hz⟩ := X.divide u.val
  have h (g : G) : r • d0 H z g = 0 := by
    rw [d0,smul_sub,← map_smul,hz,u.property g,sub_self]
  choose c hc using fun g => (X.exactness _).mp (h g)
  have e : X.i ∘ c = d0 H z := funext hc
  have lc : LC₁ N c := by
    apply (X.lc_iff c).mp
    rw [e]
    exact fun g => (act z g).mono fun _ q => congrArg (· - z) q
  have closed : d1 L c = 0 := (X.closed_iff c).mp (by rw [e,d1_d0])
  let a : cycles L N := ⟨c,lc,closed⟩
  have inKer : X.mapH N ((boundaries L N).mkQ a) = 0 :=
    (class_zero _).mpr ⟨z,e.symm⟩
  exact ⟨⟨_,inKer⟩,z,a,hz,e.symm,rfl⟩

theorem same {x y : H1 L N} {u v : fixed H}
    (hx : Presents X N x u) (hy : Presents X N y v) :
    x = y ↔ (LinearMap.range (multiply H r)).mkQ u =
      (LinearMap.range (multiply H r)).mkQ v := by
  obtain ⟨z,a,hz,ha,rfl⟩ := hx
  obtain ⟨w,b,hw,hb,rfl⟩ := hy
  rw [class_eq,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  have diff (t : V) (g : G) :
      d0 H (z-w-X.i t) g = X.i ((a.val - b.val) g - d0 L t g) := by
    have h : d0 H (z-w-X.i t) = d0 H z - d0 H w - d0 H (X.i t) := by
      funext s
      simp only [d0,map_sub,Pi.sub_apply]
      abel
    rw [h,ha,hb,← X.map_d0]
    simp only [Function.comp_apply,Pi.sub_apply,map_sub]
  constructor
  · rintro ⟨t,ht⟩
    have inv : z-w-X.i t ∈ fixed H := by
      intro g
      apply sub_eq_zero.mp
      change d0 H _ g = 0
      rw [diff,ht,sub_self,map_zero]
    refine ⟨⟨_,inv⟩,Subtype.ext ?_⟩
    change r • (z-w-X.i t) = u.val - v.val
    rw [smul_sub,smul_sub,hz,hw,X.killed,sub_zero]
  · rintro ⟨d,hd⟩
    have h : r • d.val = u.val - v.val := congrArg Subtype.val hd
    have killed : r • (z-w-d.val) = 0 := by rw [smul_sub,smul_sub,hz,hw,h,sub_self]
    obtain ⟨t,ht⟩ := (X.exactness _).mp killed
    refine ⟨t,funext fun g => Eq.symm (sub_eq_zero.mp ?_)⟩
    apply X.injective
    rw [← diff,ht,sub_sub_cancel,map_zero,d0,d.property g,sub_self]

theorem kernel_equiv (act : Orbits H N) : Nonempty ((X.mapH N).ker ≃ residue H r) := by
  choose u hu using source (N := N) X
  let q := (LinearMap.range (multiply H r)).mkQ
  refine ⟨Equiv.ofBijective (fun x => q (u x)) ⟨?_,?_⟩⟩
  · intro a b h
    exact Subtype.ext ((same X (hu a) (hu b)).mpr h)
  · intro c
    obtain ⟨v,rfl⟩ := (LinearMap.range (multiply H r)).mkQ_surjective c
    obtain ⟨x,hx⟩ := target X act v
    exact ⟨x,(same X (hu x) hx).mp rfl⟩


variable {A : Sites G I} {O : ∀ v, A.D v → Filter (A.D v)}
    (F : ContinuousFibre.Diagram A L N O) (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))
    (pre : X.Preimage F P)

theorem selker : Nonempty ((X.selMap F P pre).ker ≃ (X.mapH N).ker) := by
  let u : (X.selMap F P pre).ker → (X.mapH N).ker := fun a =>
    ⟨a.val.val,congrArg (fun z : Torsion (Infinite F H P) r => z.val.val)
      (show X.selMap F P pre a.val = 0 from a.property)⟩
  refine ⟨Equiv.ofBijective u ⟨?_,?_⟩⟩
  · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : (X.mapH N).ker => y.val) h))
  · intro b
    have e : X.mapH N b.val = 0 := b.property
    have h : b.val ∈ Sel F :=
      (X.sel_iff F P pre b.val).mpr (by rw [e]; exact Submodule.zero_mem _)
    exact ⟨⟨⟨_,h⟩,Subtype.ext (Subtype.ext e)⟩,rfl⟩

theorem onto (act : Orbits H N) : Function.Surjective (X.selMap F P pre) := by
  intro y
  have hy : r • y.val.val = 0 := congrArg Subtype.val (show r • y.val = 0 from y.property)
  obtain ⟨x,hx⟩ := (X.mapH_image act y.val.val).mpr hy
  have h : x ∈ Sel F := by
    rw [X.sel_iff F P pre,hx]
    exact y.val.property
  exact ⟨⟨x,h⟩,Subtype.ext (Subtype.ext hx)⟩

private theorem card_of_surj {J K : Type*} [AddCommGroup J] [AddCommGroup K]
    (p : J →+ K) (sur : Function.Surjective p) :
    Nat.card J = Nat.card p.ker * Nat.card K := by
  have h : Nat.card J = Nat.card p.ker * Nat.card (J ⧸ p.ker) :=
    Submodule.card_eq_card_quotient_mul_card p.ker.toIntSubmodule
  rw [h,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective p sur).toEquiv]

include X pre in
theorem selmer_card [Finite (fixed H)] (act : Orbits H N) :
    Nat.card (Sel F) = Nat.card (fixed L) * Nat.card (Torsion (Infinite F H P) r) := by
  obtain ⟨e⟩ := selker X F P pre
  obtain ⟨h⟩ := kernel_equiv X act
  rw [card_of_surj _ (onto X F P pre act),Nat.card_congr (e.trans h),residue_card X]

variable [Fintype k]

theorem plane_card (J : G →* Module.End k (k × k)) (P : Plane G k)
    (action : ∀ g v, J g v = P.act g v) (ns : P.Nonsplit) :
    Nat.card (fixed J) = Fintype.card k ^ h0 P.l := by
  have law (v : k × k) : v ∈ fixed J ↔ v.2 = 0 ∧ ∀ g, P.l g * v.1 = v.1 := by
    change (∀ g, J g v = v) ↔ _
    simp only [action,P.fixed ns]
  unfold h0
  split
  · rename_i tr
    rw [pow_one,← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact { toFun := fun v => v.val.1
            invFun := fun c => ⟨(c,0),(law _).mpr ⟨rfl,fun g => by simp [tr]⟩⟩
            left_inv := fun v => Subtype.ext (Prod.ext rfl ((law _).mp v.property).1.symm)
            right_inv := fun _ => rfl }
  · rename_i nt
    have z (v : fixed J) : v = 0 := by
      obtain ⟨h,e⟩ := (law _).mp v.property
      apply Subtype.ext
      refine Prod.ext ?_ h
      change v.val.1 = 0
      by_contra nz
      exact nt (fun g => mul_right_cancel₀ nz ((e g).trans (one_mul _).symm))
    letI : Subsingleton (fixed J) := ⟨fun u v => (z u).trans (z v).symm⟩
    rw [pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

/-- The descent input in Diagram.Euler, obtained from the actual
coefficient sequence and the cardinality of infinite Selmer torsion. -/
theorem dimension {J : G →* Module.End k (k × k)}
    (Y : Sequence f r J H) (C : ContinuousFibre.Diagram A J N O)
    (Q : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))
    (comp : Y.Preimage C Q) (act : Orbits H N) [Finite (fixed H)]
    (M : Plane G k) (action : ∀ g v, J g v = M.act g v) (ns : M.Nonsplit)
    {d : ℕ} (torsion : Nat.card (Torsion (Infinite C H Q) r) = Fintype.card k ^ d)
    [Module.Finite k (Sel C)] :
    d + h0 M.l = Module.finrank k (Sel C) := by
  letI : Fintype (Sel C) := Fintype.ofEquiv _ (Module.finBasis k (Sel C)).equivFun.symm.toEquiv
  have h := selmer_card Y C Q comp act
  rw [plane_card J M action ns,torsion,Nat.card_eq_fintype_card,
    Module.card_fintype (Module.finBasis k (Sel C)),Fintype.card_fin,
    ← pow_add,Nat.add_comm (h0 M.l)] at h
  exact Nat.pow_right_injective (Fintype.one_lt_card (α := k)) h.symm

end Selmer.Line.Descent

#print axioms Selmer.Line.Descent.residue_card
#print axioms Selmer.Line.Descent.kernel_equiv
#print axioms Selmer.Line.Descent.selmer_card
#print axioms Selmer.Line.Descent.dimension
