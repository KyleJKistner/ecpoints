import Bridge.EulerRank

/-!
# Equivariant maps from additive groups and finite-index lattices

The characteristic is prime to the group order. Maps to a representation in this
characteristic satisfy an extension lemma with an explicit divisibility obstruction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ECPoints.Lattice
open Function

variable {p : ℕ} {H : Type} [Group H]
  {U A C W : Type} [AddCommGroup U] [AddCommGroup A] [AddCommGroup C]
  [AddCommGroup W] [Module (ZMod p) W]

abbrev Action (H A : Type) [Group H] [AddCommGroup A] := H →* Multiplicative (AddAut A)

def eqHomSubgroup (α : Action H U) (ρ : Representation (ZMod p) H W) :
    AddSubgroup (U →+ W) where
  carrier := {f | ∀ h u, f ((α h).toAdd u) = ρ h (f u)}
  zero_mem' := by intro h u; simp
  add_mem' := by
    intro f g hf hg h u
    change f ((α h).toAdd u) + g ((α h).toAdd u) = ρ h (f u + g u)
    rw [hf h u, hg h u, map_add]
  neg_mem' := by
    intro f hf h u
    change -f ((α h).toAdd u) = ρ h (-f u)
    rw [hf h u, map_neg]

/-- Equivariant additive maps, regarded as an additive group. -/
abbrev EH (α : Action H U) (ρ : Representation (ZMod p) H W) :=
  ↥(eqHomSubgroup α ρ)

theorem EH.comm {α : Action H U} {ρ : Representation (ZMod p) H W}
    (f : EH α ρ) (h : H) (u : U) : f.val ((α h).toAdd u) = ρ h (f.val u) := f.property h u


/-- Restriction of an action to a stable subgroup. -/
def onSubgroup (β : Action H A) (D : AddSubgroup A)
    (hs : ∀ h : H, ∀ a : A, a ∈ D → (β h).toAdd a ∈ D) : Action H D where
  toFun h := Multiplicative.ofAdd
    { toFun := fun a => ⟨(β h).toAdd a.val, hs h a.val a.property⟩
      invFun := fun a => ⟨(β h⁻¹).toAdd a.val, hs h⁻¹ a.val a.property⟩
      left_inv := fun a => Subtype.ext (show (β h⁻¹ * β h).toAdd a.val = a.val by
        rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun a => Subtype.ext (show (β h * β h⁻¹).toAdd a.val = a.val by
        rw [← map_mul, mul_inv_cancel, map_one]; rfl)
      map_add' := fun a b => Subtype.ext (map_add (β h).toAdd a.val b.val) }
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro a
    apply Subtype.ext
    change (β 1).toAdd a.val = a.val
    rw [map_one]; rfl
  map_mul' := by
    intro h k
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro a
    apply Subtype.ext
    change (β (h*k)).toAdd a.val = (β h).toAdd ((β k).toAdd a.val)
    rw [map_mul]; rfl

/-- The action on the subgroup killed by p. -/
def onTorsion (β : Action H A) (p : ℕ) :
    Action H (AddSubgroup.torsionBy A (p : ℤ)) :=
  onSubgroup β _ (by
    intro h a ha
    rw [AddSubgroup.torsionBy.nsmul_iff] at ha ⊢
    rw [← map_nsmul, ha, map_zero])

@[simp] theorem onTorsion_apply (β : Action H A) (p : ℕ) (h : H)
    (a : AddSubgroup.torsionBy A (p : ℤ)) :
    ((onTorsion β p h).toAdd a).val = (β h).toAdd a.val := rfl


section Lift
variable (p) [Fact p.Prime]

private theorem killed (w : W) : p • w = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl,
    zero_smul]

/-- Factor across a surjection if the kernel vanishes. -/
private theorem factor_add (f : U →+ A) (hs : Surjective f)
    (g : U →+ W) (h : ∀ u, f u = 0 → g u = 0) :
    ∃ k : A →+ W, ∀ u, k (f u) = g u := by
  have same {u v : U} (h' : f u = f v) : g u = g v := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ (by rw [map_sub, h', sub_self])
  choose lift hl using hs
  refine ⟨AddMonoidHom.mk' (fun a => g (lift a)) ?_, ?_⟩
  · intro a b
    rw [← map_add]
    exact same (by rw [hl, map_add, hl, hl])
  · intro u
    exact same (hl _)

omit [Module (ZMod p) W] in
/-- Linear extension from a subgroup of an elementary abelian p-group. -/
private theorem extend_elementary
    (f : U →+ A) (ha : ∀ a : A, p • a = 0)
    (g : U →+ W) (h : ∀ u, f u = 0 → g u = 0) :
    ∃ k : A →+ W, ∀ u, k (f u) = g u := by
  let _ : Module (ZMod p) A := AddCommGroup.zmodModule ha
  let _ : Module (ZMod p) f.range :=
    AddCommGroup.zmodModule (fun x => Subtype.ext (ha x.val))
  obtain ⟨g', hg'⟩ := factor_add f.rangeRestrict f.rangeRestrict_surjective g
    (fun u hu => h u (congrArg Subtype.val hu))
  let inc := f.range.subtype.toZModLinearMap p
  obtain ⟨r, hr⟩ := inc.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ e => Subtype.ext e))
  refine ⟨g'.comp r.toAddMonoidHom, fun u => ?_⟩
  have e := LinearMap.congr_fun hr (f.rangeRestrict u)
  exact (congrArg g' e).trans (hg' u)

omit [Module (ZMod p) W] in
private theorem extend_divisible (f : U →+ A) (g : U →+ W)
    (h : ∀ u a, f u = p • a → g u = 0) :
    ∃ k : A →+ W, ∀ u, k (f u) = g u := by
  let D := (nsmulAddMonoidHom (α := A) p).range
  let q := QuotientAddGroup.mk' D
  have ha (a : A ⧸ D) : p • a = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective D a
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := extend_elementary p (q.comp f) ha g (by
    intro u hu
    have e : f u ∈ D := (QuotientAddGroup.eq_zero_iff _).mp hu
    obtain ⟨a, he⟩ := e
    exact h u a he.symm)
  exact ⟨k.comp q, hk⟩

end Lift


/-- Compatibility of an additive map with two actions. -/
def Commutes (α : Action H U) (β : Action H A) (f : U →+ A) : Prop :=
  ∀ h u, f ((α h).toAdd u) = (β h).toAdd (f u)

variable {α : Action H U} {β : Action H A} {γ : Action H C}

/-- Precomposition with an equivariant map. -/
def pull (ρ : Representation (ZMod p) H W) (f : U →+ A)
    (he : Commutes α β f) : EH β ρ →+ EH α ρ :=
  AddMonoidHom.mk' (fun g => ⟨g.val.comp f, fun h u => by
    rw [AddMonoidHom.comp_apply, he h u, EH.comm]
    rfl⟩) (fun _ _ => rfl)

private theorem pull_injective (ρ : Representation (ZMod p) H W) {f : U →+ A}
    (he : Commutes α β f) (hs : Surjective f) : Injective (pull ρ f he) := by
  intro g g' e
  refine Subtype.ext (AddMonoidHom.ext fun a => ?_)
  obtain ⟨u, rfl⟩ := hs a
  exact DFunLike.congr_fun (congrArg Subtype.val e) u

private theorem mem_pull (ρ : Representation (ZMod p) H W)
    {f : U →+ A} (he : Commutes α β f) (hs : Surjective f) (g : EH α ρ)
    (hg : ∀ u, f u = 0 → g.val u = 0) :
    ∃ k : EH β ρ, ∀ u, k.val (f u) = g.val u := by
  obtain ⟨k, hk⟩ := factor_add f hs g.val hg
  refine ⟨⟨k, ?_⟩, hk⟩
  intro h a
  obtain ⟨u, rfl⟩ := hs a
  rw [← he h u, hk, hk, EH.comm]


variable [Finite H] [Fact p.Prime]

/-- Extension criterion for maps to a representation in coprime characteristic.
The subgroup in the source that maps into pA is the complete obstruction. -/
theorem extend_EH {ρ : Representation (ZMod p) H W}
    (hp : ¬ p ∣ Nat.card H) {f : U →+ A} (he : Commutes α β f)
    (g : EH α ρ) (hg : ∀ u a, f u = p • a → g.val u = 0) :
    ∃ k : EH β ρ, ∀ u, k.val (f u) = g.val u := by
  obtain ⟨k, hk⟩ := extend_divisible p f g.val hg
  let _ := Fintype.ofFinite H
  let d := (Nat.card H : ZMod p)
  have hd : d ≠ 0 := fun h => hp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let term (a : A) (h : H) : W := ρ h⁻¹ (k ((β h).toAdd a))
  let L : A →+ W := AddMonoidHom.mk' (fun a => d⁻¹ • ∑ h, term a h) (by
    intro a b
    simp only [term, map_add, Finset.sum_add_distrib, smul_add])
  refine ⟨⟨L, ?_⟩, ?_⟩
  · intro h a
    change d⁻¹ • (∑ j, term ((β h).toAdd a) j) = ρ h (d⁻¹ • ∑ j, term a j)
    rw [map_smul, map_sum]
    apply congrArg (fun x : W => d⁻¹ • x)
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight h) (fun j => ρ h (term a j))]
    apply Finset.sum_congr rfl
    intro j _
    change ρ j⁻¹ (k ((β j * β h).toAdd a)) =
      ρ h (ρ (j*h)⁻¹ (k ((β (j*h)).toAdd a)))
    rw [map_mul β, ← Module.End.mul_apply, ← map_mul ρ, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel, one_mul]
  · intro u
    change d⁻¹ • (∑ h, term (f u) h) = g.val u
    have hterm (h : H) : term (f u) h = g.val u := by
      unfold term
      rw [← he h u, hk, EH.comm, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
        map_one]
      rfl
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact inv_smul_smul₀ hd _

private theorem pull_surj_elem (ρ : Representation (ZMod p) H W)
    (hp : ¬ p ∣ Nat.card H) {f : U →+ A} (he : Commutes α β f)
    (hi : Injective f) (ha : ∀ a : A, p • a = 0) :
    Surjective (pull ρ f he) := by
  intro g
  obtain ⟨k, hk⟩ := extend_EH hp he g (by
    intro u a hu
    rw [ha, ← map_zero f] at hu
    rw [hi hu, map_zero])
  exact ⟨k, Subtype.ext (AddMonoidHom.ext hk)⟩

section Counts

private theorem card_range_ker (f : U →+ A) :
    Nat.card U = Nat.card f.range * Nat.card f.ker :=
  (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).trans
    (congrArg (· * Nat.card f.ker)
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv))

private theorem card_range_of_inj {f : U →+ A} (hi : Injective f) :
    Nat.card f.range = Nat.card U :=
  (Nat.card_congr (Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)).symm

private theorem card_range_of_surj {f : U →+ A} (hs : Surjective f) :
    Nat.card f.range = Nat.card A :=
  Nat.card_congr (Equiv.ofBijective f.range.subtype
    ⟨fun _ _ h => Subtype.ext h, fun a => ⟨⟨a, hs a⟩, rfl⟩⟩)

private theorem exact_eq {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] {f : X →+ Y} {g : Y →+ Z}
    (hf : ∀ x, g (f x) = 0) (hg : ∀ y, g y = 0 → ∃ x, f x = y) :
    g.ker = f.range := by
  ext y
  exact ⟨fun hy => hg y hy, by rintro ⟨x,rfl⟩; exact hf x⟩

end Counts

omit [Finite H] in
private theorem ker_pull_of_surj (ρ : Representation (ZMod p) H W)
    {f : U →+ A} {q : A →+ C} (hf : Commutes α β f) (hq : Commutes β γ q)
    (hs : Surjective q) (he : ∀ a, q a = 0 ↔ ∃ u, f u = a) :
    (pull ρ f hf).ker = (pull ρ q hq).range := by
  apply exact_eq
  · intro k
    refine Subtype.ext (AddMonoidHom.ext fun u => ?_)
    change k.val (q (f u)) = 0
    rw [(he _).mpr ⟨u, rfl⟩, map_zero]
  · intro g hg
    obtain ⟨k,hk⟩ := mem_pull ρ hq hs g (by
      intro a ha
      obtain ⟨u, rfl⟩ := (he a).mp ha
      exact DFunLike.congr_fun (congrArg Subtype.val hg) u)
    exact ⟨k, Subtype.ext (AddMonoidHom.ext hk)⟩

private theorem ker_pull_of_div (ρ : Representation (ZMod p) H W)
    (hp : ¬ p ∣ Nat.card H) {f : U →+ A} {q : A →+ C}
    (hf : Commutes α β f) (hq : Commutes β γ q)
    (he : ∀ a, (∃ c, q a = p • c) ↔ ∃ u, f u = a) :
    (pull ρ f hf).ker = (pull ρ q hq).range := by
  apply exact_eq
  · intro k
    refine Subtype.ext (AddMonoidHom.ext fun u => ?_)
    change k.val (q (f u)) = 0
    obtain ⟨c,hc⟩ := (he _).mpr ⟨u, rfl⟩
    rw [hc, map_nsmul]
    exact killed p _
  · intro g hg
    obtain ⟨k,hk⟩ := extend_EH hp hq g (by
      intro a c ha
      obtain ⟨u, rfl⟩ := (he a).mp ⟨c,ha⟩
      exact DFunLike.congr_fun (congrArg Subtype.val hg) u)
    exact ⟨k, Subtype.ext (AddMonoidHom.ext hk)⟩

/-- The equivariant maps from p-torsion and from the full finite group have
the same cardinality.  The proof uses induction on the cardinality of pC. -/
theorem card_EH_of_finite (γ : Action H C) (ρ : Representation (ZMod p) H W)
    [Finite C] (hp : ¬ p ∣ Nat.card H) :
    Nat.card (EH γ ρ) = Nat.card (EH (onTorsion γ p) ρ) := by
  suffices aux : ∀ n : ℕ, ∀ (B : Type) [AddCommGroup B] [Finite B] (δ : Action H B),
      Nat.card B = n → Nat.card (EH δ ρ) = Nat.card (EH (onTorsion δ p) ρ) from
    aux _ C γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ δ hn
    let m : B →+ B := nsmulAddMonoidHom p
    let T := AddSubgroup.torsionBy B (p : ℤ)
    by_cases hs : Surjective m
    · have hi := Finite.injective_iff_surjective.mpr hs
      have tv (t : T) : t.val = 0 := by
        apply hi
        rw [map_zero]
        exact AddSubgroup.torsionBy.nsmul_iff.mp t.property
      have z (g : EH δ ρ) : g = 0 := by
        refine Subtype.ext (AddMonoidHom.ext fun b => ?_)
        obtain ⟨x,rfl⟩ := hs b
        change g.val (p • x) = 0
        rw [map_nsmul]
        exact killed p _
      have z' (g : EH (onTorsion δ p) ρ) : g = 0 := by
        refine Subtype.ext (AddMonoidHom.ext fun b => ?_)
        rw [show b = 0 from Subtype.ext (tv b), map_zero, map_zero]
      have : Subsingleton (EH δ ρ) := ⟨fun x y => (z x).trans (z y).symm⟩
      have : Subsingleton (EH (onTorsion δ p) ρ) := ⟨fun x y => (z' x).trans (z' y).symm⟩
      exact Nat.card_unique.trans Nat.card_unique.symm
    let D := m.range
    have hlt : Nat.card D < n := by
      let _ := Fintype.ofFinite B
      let _ := Fintype.ofFinite D
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      obtain ⟨b,hb⟩ := not_forall.mp hs
      apply Fintype.card_lt_of_injective_of_notMem D.subtype (fun _ _ e => Subtype.ext e)
        (b := b)
      rintro ⟨a,rfl⟩
      exact hb a.property
    have stable : ∀ h : H, ∀ b : B, b ∈ D → (δ h).toAdd b ∈ D := by
      rintro h _ ⟨x,rfl⟩
      exact ⟨(δ h).toAdd x, (map_nsmul (δ h).toAdd p x).symm⟩
    let ε := onSubgroup δ D stable
    have hind := ih _ hlt D ε rfl


    let T' := AddSubgroup.torsionBy D (p : ℤ)
    let j : T' →+ T := (D.subtype.comp T'.subtype).codRestrict T (by
      intro t
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp t.property))
    have hπ : Commutes δ ε m.rangeRestrict := by
      intro h x
      exact Subtype.ext (map_nsmul (δ h).toAdd p x).symm
    have hi : Commutes (onTorsion δ p) δ T.subtype := fun _ _ => rfl
    have hj : Commutes (onTorsion ε p) (onTorsion δ p) j := fun _ _ => rfl
    have ex₁ := ker_pull_of_surj ρ hi hπ m.rangeRestrict_surjective (by
      intro b
      constructor
      · intro hb
        exact ⟨⟨b,AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val hb)⟩, rfl⟩
      · rintro ⟨t,rfl⟩
        exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp t.property))
    have ex₂ := ker_pull_of_div ρ hp hj hi (by
      intro t
      constructor
      · rintro ⟨b,hb⟩
        let x : D := ⟨t.val, b, hb.symm⟩
        exact ⟨⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr
          (Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp t.property))⟩, rfl⟩
      · rintro ⟨t',rfl⟩
        obtain ⟨x,hx⟩ := t'.val.property
        exact ⟨x,hx.symm⟩)
    have pi := pull_injective ρ hπ m.rangeRestrict_surjective
    have sj := pull_surj_elem ρ hp hj
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) h)))
      AddSubgroup.torsionBy.nsmul
    rw [card_range_ker (pull ρ T.subtype hi), card_range_ker (pull ρ j hj),
      ex₁, ex₂, card_range_of_inj pi, card_range_of_surj sj, hind, mul_comm]

/-- The middle two terms of the dual exact sequence. If q(a) is p-torsion
and p·a = f(u), the connecting map sends g to the map q(a) ↦ g(u). -/
private theorem connecting_exact (ρ : Representation (ZMod p) H W)
    (hp : ¬ p ∣ Nat.card H) {f : U →+ A} {q : A →+ C}
    (hf : Commutes α β f) (hq : Commutes β γ q)
    (hi : Injective f) (hs : Surjective q) (he : ∀ a, q a = 0 ↔ ∃ u, f u = a)
    {qt : AddSubgroup.torsionBy A (p : ℤ) →+ AddSubgroup.torsionBy C (p : ℤ)}
    (hqt : Commutes (onTorsion β p) (onTorsion γ p) qt)
    (hqa : ∀ t, (qt t).val = q t.val) :
    ∃ d : EH α ρ →+ EH (onTorsion γ p) ρ,
      d.ker = (pull ρ f hf).range ∧ (pull ρ qt hqt).ker = d.range := by
  let T := AddSubgroup.torsionBy C (p : ℤ)
  let S := T.comap q
  let r : S →+ T := (q.comp S.subtype).codRestrict T (fun a => a.property)
  have rs : Surjective r := by
    intro t
    obtain ⟨a,ha⟩ := hs t.val
    exact ⟨⟨a, show q a ∈ T from ha.symm ▸ t.property⟩, Subtype.ext ha⟩
  have stable : ∀ h : H, ∀ a : A, a ∈ S → (β h).toAdd a ∈ S := by
    intro h a ha
    change q ((β h).toAdd a) ∈ T
    rw [hq]
    exact ((onTorsion γ p h).toAdd ⟨q a,ha⟩).property
  let σ := onSubgroup β S stable
  have er : Commutes σ (onTorsion γ p) r :=
    fun h a => Subtype.ext (hq h a.val)
  have mul : ∀ a : S, ∃ u : U, f u = p • a.val := by
    intro a
    apply (he _).mp
    rw [map_nsmul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp a.property
  choose m hm using mul
  let s : S →+ U := AddMonoidHom.mk' m (by
    intro a b
    apply hi
    rw [map_add, hm, hm, hm, AddSubgroup.coe_add, smul_add])
  have fs (a : S) : f (s a) = p • a.val := hm a
  have es : Commutes σ α s := by
    intro h a
    apply hi
    rw [fs, hf, fs, map_nsmul]
    rfl
  have reduce (a : S) (ha : r a = 0) : ∃ u, s a = p • u := by
    have hq0 : q a.val = 0 := congrArg Subtype.val ha
    obtain ⟨u,hu⟩ := (he _).mp hq0
    exact ⟨u, hi (by rw [fs, map_nsmul, hu])⟩
  have make (g : EH α ρ) :
      ∃ z : EH (onTorsion γ p) ρ, ∀ a : S, z.val (r a) = g.val (s a) := by
    apply mem_pull ρ er rs (pull ρ s es g)
    intro a ha
    obtain ⟨u,hu⟩ := reduce a ha
    change g.val (s a) = 0
    rw [hu, map_nsmul]
    exact killed p _
  choose lift hl using make
  let d : EH α ρ →+ EH (onTorsion γ p) ρ := AddMonoidHom.mk' lift (by
    intro g k
    refine Subtype.ext (AddMonoidHom.ext fun t => ?_)
    obtain ⟨a,rfl⟩ := rs t
    change (lift (g+k)).val (r a) = (lift g).val (r a) + (lift k).val (r a)
    rw [hl, hl, hl]; rfl)
  have ds (g : EH α ρ) (a : S) : (d g).val (r a) = g.val (s a) := hl g a
  refine ⟨d,?_,?_⟩

  · apply exact_eq
    · intro k
      refine Subtype.ext (AddMonoidHom.ext fun t => ?_)
      obtain ⟨a,rfl⟩ := rs t
      rw [ds]
      change k.val (f (s a)) = 0
      rw [fs, map_nsmul]
      exact killed p _
    · intro g hg
      obtain ⟨k,hk⟩ := extend_EH hp hf g (by
        intro u a hu
        have ha : q a ∈ T := AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, ← hu]
          exact (he _).mpr ⟨u,rfl⟩)
        let x : S := ⟨a,ha⟩
        have sx : s x = u := hi ((fs x).trans hu.symm)
        rw [← sx, ← ds, hg]
        rfl)
      exact ⟨k, Subtype.ext (AddMonoidHom.ext hk)⟩
  · apply exact_eq
    · intro g
      refine Subtype.ext (AddMonoidHom.ext fun t => ?_)
      let a : S := ⟨t.val, show q t.val ∈ T from hqa t ▸ (qt t).property⟩
      have ra : qt t = r a := Subtype.ext (hqa t)
      have sa : s a = 0 := hi (by
        rw [fs, map_zero]
        exact AddSubgroup.torsionBy.nsmul_iff.mp t.property)
      change (d g).val (qt t) = 0
      rw [ra, ds, sa, map_zero]
    · intro z hz
      obtain ⟨g,hg⟩ := extend_EH hp es (pull ρ r er z) (by
        intro a u hu
        let t : AddSubgroup.torsionBy A (p : ℤ) :=
          ⟨a.val - f u, AddSubgroup.torsionBy.nsmul_iff.mpr (by
            rw [smul_sub, ← fs, hu, map_nsmul, sub_self])⟩
        have rt : qt t = r a := by
          apply Subtype.ext
          rw [hqa]
          change q (a.val - f u) = q a.val
          rw [map_sub, (he _).mpr ⟨u,rfl⟩, sub_zero]
        change z.val (r a) = 0
        rw [← rt]
        exact DFunLike.congr_fun (congrArg Subtype.val hz) t)
      refine ⟨g,Subtype.ext (AddMonoidHom.ext fun t => ?_)⟩
      obtain ⟨a,rfl⟩ := rs t
      exact (ds g a).trans (hg a)


/-- Restrict an additive map to the subgroups killed by p. -/
def torsionMap (p : ℕ) (f : U →+ A) :
    AddSubgroup.torsionBy U (p : ℤ) →+ AddSubgroup.torsionBy A (p : ℤ) :=
  (f.comp (AddSubgroup.torsionBy U (p : ℤ)).subtype).codRestrict _ (by
    intro t
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    change p • f t.val = 0
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp t.property, map_zero])

omit [Finite H] [Fact p.Prime] in
theorem torsionMap_commutes (p : ℕ) {f : U →+ A} (hf : Commutes α β f) :
    Commutes (onTorsion α p) (onTorsion β p) (torsionMap p f) :=
  fun h t => Subtype.ext (hf h t.val)

/-- Exact-sequence form of the index formula. No p-torsion restriction on U
is needed in this symmetric identity. -/
theorem card_EH_of_exact (ρ : Representation (ZMod p) H W)
    (hp : ¬ p ∣ Nat.card H) [Finite C] {f : U →+ A} {q : A →+ C}
    (hf : Commutes α β f) (hq : Commutes β γ q)
    (hi : Injective f) (hs : Surjective q) (he : ∀ a, q a = 0 ↔ ∃ u, f u = a) :
    Nat.card (EH β ρ) * Nat.card (EH (onTorsion α p) ρ) =
      Nat.card (EH α ρ) * Nat.card (EH (onTorsion β p) ρ) := by
  have hft := torsionMap_commutes p hf
  have hqt := torsionMap_commutes p hq
  have ti : Injective (torsionMap p f) := by
    intro x y h
    exact Subtype.ext (hi (congrArg (fun t : AddSubgroup.torsionBy A (p : ℤ) => t.val) h))
  have ex₀ := ker_pull_of_surj ρ hf hq hs he
  obtain ⟨d, ex₁, ex₂⟩ := connecting_exact ρ hp hf hq hi hs he hqt (fun _ => rfl)
  have ex₃ := ker_pull_of_div ρ hp hft hqt (by
    intro a
    constructor
    · rintro ⟨c,hc⟩
      rw [AddSubgroup.torsionBy.nsmul] at hc
      have ha : q a.val = 0 := congrArg Subtype.val hc
      obtain ⟨u, hu⟩ := (he _).mp ha
      have tue : p • u = 0 := hi (by
        rw [map_nsmul, hu, AddSubgroup.torsionBy.nsmul_iff.mp a.property, map_zero])
      exact ⟨⟨u,AddSubgroup.torsionBy.nsmul_iff.mpr tue⟩, Subtype.ext hu⟩
    · rintro ⟨u,rfl⟩
      exact ⟨0, (show torsionMap p q (torsionMap p f u) = 0 from
        Subtype.ext ((he _).mpr ⟨u.val,rfl⟩)).trans (smul_zero p).symm⟩)
  have pi := pull_injective ρ hq hs
  have sf := pull_surj_elem ρ hp hft ti AddSubgroup.torsionBy.nsmul
  rw [card_range_ker (pull ρ f hf), card_range_ker d,
    card_range_ker (pull ρ (torsionMap p f) hft), ex₀, ex₁, ex₃,
    card_range_of_inj pi, card_range_of_surj sf, card_EH_of_finite γ ρ hp,
    card_range_ker (pull ρ (torsionMap p q) hqt), ex₂]
  ac_rfl


omit [Finite H] in
private theorem range_stable {f : U →+ A} (hf : Commutes α β f) (h : H) :
    f.range.map (β h).toAdd.toAddMonoidHom = f.range := by
  ext a
  constructor
  · rintro ⟨_, ⟨u,rfl⟩,rfl⟩
    exact ⟨(α h).toAdd u,hf h u⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := (α h).toAdd.surjective u
    exact ⟨f v, ⟨v,rfl⟩, (hf h v).symm.trans (congrArg f hv)⟩

/-- The induced action on the quotient by the range of an equivariant map. -/
def quotientAction {f : U →+ A} (hf : Commutes α β f) :
    Action H (A ⧸ f.range) where
  toFun h := Multiplicative.ofAdd
    (QuotientAddGroup.congr f.range f.range (β h).toAdd (range_stable hf h))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro a
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective f.range a
    change QuotientAddGroup.mk' f.range ((β 1).toAdd x) = QuotientAddGroup.mk' f.range x
    rw [map_one]; rfl
  map_mul' := by
    intro h k
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro a
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective f.range a
    change QuotientAddGroup.mk' f.range ((β (h*k)).toAdd x) =
      QuotientAddGroup.mk' f.range ((β h).toAdd ((β k).toAdd x))
    rw [map_mul]; rfl

/-- Equivariant finite-index identity with both torsion factors retained.
The formula even holds for Nat.card with no extra finiteness assumptions
on the Hom groups. -/
theorem card_EH_of_finiteIndex_mul (α : Action H U) (β : Action H A)
    (ρ : Representation (ZMod p) H W)
    (f : U →+ A) (hinj : Injective f) [f.range.FiniteIndex]
    (heq : ∀ h u, f ((α h).toAdd u) = (β h).toAdd (f u))
    (hp : ¬ p ∣ Nat.card H) :
    Nat.card (EH β ρ) * Nat.card (EH (onTorsion α p) ρ) =
      Nat.card (EH α ρ) * Nat.card (EH (onTorsion β p) ρ) := by
  have hf : Commutes α β f := heq
  have hq : Commutes β (quotientAction hf) (QuotientAddGroup.mk' f.range) :=
    fun _ _ => rfl
  have : Finite (A ⧸ f.range) :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  exact card_EH_of_exact ρ hp hf hq hinj (QuotientAddGroup.mk'_surjective f.range)
    (fun a => QuotientAddGroup.eq_zero_iff a)

/-- Equivariant finite-index formula for a p-torsion-free sublattice. -/
theorem card_EH_of_finiteIndex (α : Action H U) (β : Action H A)
    (ρ : Representation (ZMod p) H W)
    (f : U →+ A) (hinj : Injective f) [f.range.FiniteIndex]
    (heq : ∀ h u, f ((α h).toAdd u) = (β h).toAdd (f u))
    (ht : ∀ u : U, p • u = 0 → u = 0) (hp : ¬ p ∣ Nat.card H) :
    Nat.card (EH β ρ) = Nat.card (EH α ρ) * Nat.card (EH (onTorsion β p) ρ) := by
  have tz (t : AddSubgroup.torsionBy U (p : ℤ)) : t = 0 :=
    Subtype.ext (ht _ (AddSubgroup.torsionBy.nsmul_iff.mp t.property))
  have : Subsingleton (EH (onTorsion α p) ρ) := by
    refine ⟨fun g k => Subtype.ext (AddMonoidHom.ext fun t => ?_)⟩
    rw [tz t, map_zero, map_zero]
  have e := card_EH_of_finiteIndex_mul α β ρ f hinj heq hp
  rw [Nat.card_unique (α := EH (onTorsion α p) ρ), mul_one] at e
  exact e

end ECPoints.Lattice

#print axioms ECPoints.Lattice.extend_EH
#print axioms ECPoints.Lattice.card_EH_of_finite
#print axioms ECPoints.Lattice.card_EH_of_finiteIndex_mul
#print axioms ECPoints.Lattice.card_EH_of_finiteIndex
