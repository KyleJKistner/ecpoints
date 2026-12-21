import Selmer.GeoLattice


/-!
# Exact point indices at every uniformizer power

On an arbitrary point lattice, a sufficiently high p-power multiple of
the full point group is a finite-index subgroup with no p-torsion.
Every endomorphism and every automorphism restricts to it. This lets us
extract a (p−1)-st root in the index calculation without assuming that
the supplied lattice is stable under the isogeny.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart

open Selmer Selmer.KummerPreimage Selmer.KummerPreimage.Index
namespace Uniform

variable {Y : Type*} [AddCommGroup Y] {p d : ℕ}

def multiple (n : ℕ) (Y : Type*) [AddCommGroup Y] := (n : AddMonoid.End Y).range

variable (m : ℕ)

def on (f : AddMonoid.End Y) : AddMonoid.End (multiple m Y) :=
  (f.domRestrict _).codRestrict _ (by
    rintro ⟨_,⟨x,rfl⟩⟩
    exact ⟨f x,(map_nsmul f m x).symm⟩)

lemma on_pow (f : AddMonoid.End Y) (n : ℕ) (x : multiple m Y) :
    (f ^ n) x.val = ((on m f ^ n) x).val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change f ((f ^ n) x.val) = _
    rw [ih]
    rfl

lemma on_equiv (u : Y ≃+ Y) : Function.Bijective (on m u.toAddMonoidHom) :=
  ⟨fun _ _ h => Subtype.ext (u.injective (congrArg Subtype.val h)),
    fun y => ⟨on m u.symm.toAddMonoidHom y,Subtype.ext (u.apply_symm_apply _)⟩⟩

variable (V : PointLattice Y p d) (hp : 1 < p)

include V in
lemma finite_ker (n : ℕ) : Finite (↑(p ^ n) : AddMonoid.End Y).ker :=
  Set.finite_coe_iff.mpr (V.finite_primary.subset (fun _ hx => ⟨n,hx⟩))

include V hp in
lemma finite_multiple (n : ℕ) : Finite (Y ⧸ multiple (p ^ n) Y) := by
  have := finite_ker V n
  apply Nat.finite_of_card_ne_zero
  change index (↑(p ^ n) : AddMonoid.End Y) ≠ 0
  rw [V.point_index]
  exact mul_ne_zero (pow_ne_zero _ (by omega)) Nat.card_pos.ne'

include V in
lemma stabilizes :
    ∃ m : ℕ, ∀ x : Y, (∃ n : ℕ, (p ^ n) • x = 0) → (p ^ m) • x = 0 := by
  have := V.finite_primary.to_subtype
  choose n hn using fun x : PointLattice.primary Y p =>
    (show ∃ n : ℕ, (p ^ n) • x.val = 0 from x.property)
  obtain ⟨m,hm⟩ := Finite.exists_le n
  refine ⟨m,fun y hy => ?_⟩
  let z : PointLattice.primary Y p := ⟨y,hy⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (hm z)
  change (p ^ m) • z.val = 0
  rw [hr,add_comm,pow_add,mul_smul,hn,smul_zero]

include V hp in
lemma adapted :
    ∃ b : ℕ, Finite (Y ⧸ multiple b Y) ∧
      Function.Injective (p : AddMonoid.End (multiple b Y)) ∧
      index (p : AddMonoid.End (multiple b Y)) = p ^ ((p-1)*d) := by
  obtain ⟨e,he⟩ := stabilizes V
  let b := p ^ e
  have hf := finite_multiple V hp e
  have inj : Function.Injective (p : AddMonoid.End (multiple b Y)) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨_,⟨x,rfl⟩⟩ hx
    exact Subtype.ext (he x ⟨e+1,by
      rw [pow_succ',mul_smul]
      exact congrArg Subtype.val hx⟩)
  refine ⟨b,hf,inj,?_⟩
  have hm := V.point_index 1
  rw [pow_one,mul_one] at hm
  have h := finite_ker V 1
  rw [pow_one] at h
  have hr := Index.lattice (multiple b Y) (p : AddMonoid.End Y)
    (p : AddMonoid.End (multiple b Y)) (fun _ => rfl) inj
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hr.symm.trans hm)



variable (f : AddMonoid.End Y)
  (ram : ∃ u : Y ≃+ Y, ∀ x, (f ^ (p-1)) x = p • u x)

include hp ram in
lemma root_index (inj : Function.Injective (p : AddMonoid.End (multiple m Y)))
    (size : index (p : AddMonoid.End (multiple m Y)) = p ^ ((p-1)*d)) :
    Function.Injective (on m f) ∧ index (on m f) = p ^ d := by
  obtain ⟨u,hu⟩ := ram
  let v := on m u.toAddMonoidHom
  have hv : Function.Bijective v := on_equiv m u
  have hr : (on m f) ^ (p-1) = (p : AddMonoid.End (multiple m Y)).comp v := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    erw [← on_pow,hu]
    rfl
  have hi : Function.Injective (on m f) := by
    intro x y h
    apply hv.1
    apply inj
    change ((p : AddMonoid.End (multiple m Y)).comp v) x =
      ((p : AddMonoid.End (multiple m Y)).comp v) y
    rw [← hr,show p-1 = (p-2)+1 from by omega,pow_succ]
    exact congrArg ((on m f) ^ (p-2)) h
  refine ⟨hi,Nat.pow_left_injective (n := p-1) (by omega) ?_⟩
  change index (on m f) ^ (p-1) = (p ^ d) ^ (p-1)
  rw [← Index.power _ hi,hr,← pow_mul,mul_comm d,← size]
  have r : ((p : AddMonoid.End (multiple m Y)).comp v).range =
      (p : AddMonoid.End (multiple m Y)).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨v x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := hv.2 x
      exact ⟨y,rfl⟩
  unfold index cokernel
  rw [r]

include V hp ram in
theorem index_power (n : ℕ) :
    Finite (f ^ n).ker ∧ Finite (cokernel (f ^ n)) ∧
      index (f ^ n) = p ^ (d*n) * Nat.card (f ^ n).ker := by
  obtain ⟨b,hb,inj,size⟩ := adapted V hp
  obtain ⟨reg,idx⟩ := root_index b hp f ram inj size
  have hr : Function.Injective ((on b f) ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact Function.injective_id
    | succ n ih => rw [pow_succ]; exact ih.comp reg
  have hk : Finite (f ^ n).ker := by
    apply Finite.of_injective (fun x : (f ^ n).ker => QuotientAddGroup.mk' (multiple b Y) x.val)
    intro x y h
    have hxy : x.val - y.val ∈ multiple b Y := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' _ (x.val - y.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h
    let z : multiple b Y := ⟨_,hxy⟩
    have hz : z = 0 := hr (by
      rw [map_zero]
      apply Subtype.ext
      rw [← on_pow]
      change (f ^ n) (x.val-y.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((AddMonoidHom.mem_ker.mp x.property).trans
        (AddMonoidHom.mem_ker.mp y.property).symm))
    exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hz))
  have e := Index.lattice (multiple b Y) (f^n) (on b f ^ n) (on_pow b f n) hr
  rw [Index.power _ reg,idx,← pow_mul] at e
  refine ⟨hk,Nat.finite_of_card_ne_zero ?_,e⟩
  change index (f ^ n) ≠ 0
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (by omega)) Nat.card_pos.ne'

section Tower

variable {G A R T : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} (W : Tower π L N M)

def isoMap : AddMonoid.End (rational M) := W.isogeny 1

lemma isogeny_power (n : ℕ) : (isoMap W) ^ n = W.isogeny n := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change x.val = (W.φ ^ 0) x.val
    rw [pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ,ih]
    exact AddMonoidHom.ext fun x => (W.isogeny_add n 1 x).symm

include hp in
theorem all_levels (lat : PointLattice (rational M) p d) (h : W.Ramified p) (n : ℕ) :
    Finite (W.isogeny n).ker ∧ Finite (W.quotient n) ∧
      Nat.card (W.quotient n) = p ^ (d*n) * Nat.card (W.isogeny n).ker := by
  have hr : ∃ u : rational M ≃+ rational M, ∀ x, ((isoMap W) ^ (p-1)) x = p • u x := by
    rw [isogeny_power]
    exact h
  have e := index_power lat hp _ hr n
  rw [isogeny_power] at e
  exact e

end Tower
end Uniform
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Uniform.index_power
#print axioms ECPoints.PadicChart.Uniform.all_levels
