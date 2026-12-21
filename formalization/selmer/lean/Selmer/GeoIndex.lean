import Selmer.GeoGenerators

/-!
# Computing point indices using a finite-index lattice

All cardinal identities follow from the additive first isomorphism
theorem, including the correction for the kernel on rational points.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Index

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

abbrev cokernel (f : A →+ B) := B ⧸ f.range
abbrev index (f : A →+ B) := Nat.card (cokernel f)

theorem card_range (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  have h : Nat.card A = Nat.card f.ker * Nat.card (A ⧸ f.ker) :=
    Submodule.card_eq_card_quotient_mul_card f.ker.toIntSubmodule
  rw [h,Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem card_onto (f : A →+ B) (surj : Function.Surjective f) :
    Nat.card A = Nat.card f.ker * Nat.card B := by
  have h : Nat.card A = Nat.card f.ker * Nat.card (A ⧸ f.ker) :=
    Submodule.card_eq_card_quotient_mul_card f.ker.toIntSubmodule
  rw [h,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f surj).toEquiv]

theorem card_of_kernel (f : A →+ B) (g : A →+ C)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (same : ∀ a, f a = 0 ↔ g a = 0) : Nat.card B = Nat.card C := by
  have e : f.ker = g.ker := SetLike.ext fun a => same a
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sf).toEquiv,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g sg).toEquiv,e]

variable (f : A →+ B) (g : B →+ C)

theorem compose (disjoint : ∀ b ∈ f.range, g b = 0 → b = 0) :
    index (g.comp f) * Nat.card g.ker = index f * index g := by
  let p := QuotientAddGroup.mk' f.range
  let q := QuotientAddGroup.mk' (g.comp f).range
  let r := QuotientAddGroup.mk' g.range
  let j := p.comp g.ker.subtype
  let u : cokernel f →+ cokernel (g.comp f) :=
    QuotientAddGroup.lift _ (q.comp g) (by
      rintro _ ⟨a,rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩)
  let v : cokernel (g.comp f) →+ cokernel g :=
    QuotientAddGroup.lift _ r (by
      rintro _ ⟨a,rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨f a,rfl⟩)
  have ji : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    exact Subtype.ext (disjoint _ ((QuotientAddGroup.eq_zero_iff _).mp hb) b.property)
  have vu : v.ker = u.range := by
    apply le_antisymm
    · intro c hc
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
      obtain ⟨b,rfl⟩ := (QuotientAddGroup.eq_zero_iff (N := g.range) x).mp hc
      exact ⟨p b,rfl⟩
    · rintro _ ⟨b,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
  have uj : u.ker = j.range := by
    apply le_antisymm
    · intro b hb
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff (N := (g.comp f).range) (g x)).mp hb
      refine ⟨⟨x-f a,by rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]; exact ha.symm⟩,?_⟩
      change p (x-f a) = p x
      rw [map_sub,show p (f a) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩,sub_zero]
    · rintro _ ⟨b,rfl⟩
      change q (g b.val) = 0
      rw [show g b.val = 0 from b.property,map_zero]
  have vs : Function.Surjective v := by
    intro c
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
    exact ⟨q x,rfl⟩
  have jcard := Nat.card_congr (Equiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => ji (congrArg Subtype.val h),j.rangeRestrict_surjective⟩)
  have hu := card_range u
  rw [uj,← jcard] at hu
  have hv := card_onto v vs
  rw [vu] at hv
  unfold index
  rw [hv,hu,mul_comm _ (Nat.card g.ker),mul_assoc]

theorem compose_injective (inj : Function.Injective g) :
    index (g.comp f) = index f * index g := by
  haveI : Subsingleton g.ker := ⟨fun x y => Subtype.ext (inj
    ((show g x.val = 0 from x.property).trans (show g y.val = 0 from y.property).symm))⟩
  simpa only [Nat.card_unique,mul_one] using compose f g
    (fun _ _ h => inj (h.trans (map_zero g).symm))

theorem power (f : AddMonoid.End A) (inj : Function.Injective f) (n : ℕ) :
    index (f ^ n) = (index f) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    haveI : Subsingleton (cokernel (1 : AddMonoid.End A)) := by
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      rw [← sub_eq_zero,← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a-b,rfl⟩
    exact Nat.card_unique
  | succ n ih =>
    rw [pow_succ',pow_succ]
    exact (compose_injective (f ^ n) f inj).trans (congrArg (· * index f) ih)

theorem lattice (U : AddSubgroup A) [Finite (A ⧸ U)]
    (d : AddMonoid.End A) (r : AddMonoid.End U)
    (com : ∀ x : U, d x.val = (r x).val) (inj : Function.Injective r) :
    index d = index r * Nat.card d.ker := by
  have h : d.comp U.subtype = U.subtype.comp r := AddMonoidHom.ext com
  have hd := compose U.subtype d (by
    rintro _ ⟨x,rfl⟩ hx
    have e : r x = 0 := Subtype.ext ((com x).symm.trans hx)
    rw [inj (e.trans (map_zero r).symm),map_zero])
  rw [h,compose_injective r U.subtype U.subtype_injective] at hd
  have idx : 0 < index U.subtype := by
    unfold index cokernel
    rw [AddSubgroup.range_subtype]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left idx
  rw [← hd,mul_comm (index r),mul_assoc]

end Selmer.KummerPreimage.Index

#print axioms Selmer.KummerPreimage.Index.compose
#print axioms Selmer.KummerPreimage.Index.power
#print axioms Selmer.KummerPreimage.Index.lattice
