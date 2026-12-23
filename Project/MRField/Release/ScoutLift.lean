import MRField.Level

/-!
# Two different division maps for the corrected pairing

On the first input divide by H with H πʳ = πʳ H = p^(r+1).
On the second input divide by 1 - R⁻¹, where R rotates within
a block of size p. Both preimages are killed by the same integer.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
namespace MRScout.Normal
open MRField Orbit DiscreteAction Function
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {D : AddMonoid.End M} {p e : ℕ}

structure First (ρ : DiscreteAction G M) (D : AddMonoid.End M) (n r : ℕ) where
  H : AddMonoid.End M
  left : D ^ r * H = n
  right : H * D ^ r = n
  stable : ρ.stable H
  onto : Surjective H

theorem first (hr : Ramified ρ D p e) (hp : Surjective (fun x : M => p • x)) (r : ℕ) :
    Nonempty (First ρ D (p^(r+1)) r) := by
  obtain ⟨B,hb,hb'⟩ := hr.split
  have hs : ρ.stable B := by
    intro g
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := hr.surj hp x
    have m : B (D y) = p • y := DFunLike.congr_fun hb y
    change ρ.act g (B (D y)) = B (ρ.act g (D y))
    rw [m,map_nsmul,← end_mul (ρ.act g) D, (hr.stable g).eq,end_mul]
    exact (DFunLike.congr_fun hb (ρ.act g y)).symm
  have sur : Surjective B := by
    intro x
    obtain ⟨y,rfl⟩ := hp x
    exact ⟨D y,DFunLike.congr_fun hb y⟩
  have hc : Commute B D := hb.trans hb'.symm
  refine ⟨⟨(p : AddMonoid.End M) * B ^ r,?_,?_,?_,?_⟩⟩
  · rw [← mul_assoc,(Nat.cast_commute p (D ^ r)).symm.eq,mul_assoc,
      ← hc.symm.mul_pow,hb',Nat.cast_pow,pow_succ']
  · rw [mul_assoc,← hc.mul_pow,hb,Nat.cast_pow,pow_succ']
  · exact fun g => (Nat.cast_commute p (ρ.act g)).symm.mul_right ((hs g).pow_right r)
  · exact hp.comp (level.surj B r sur)

theorem geometric {R : AddMonoid.End M} (h : ∑ j ∈ Finset.range p, R ^ j = 0) :
    ∃ V : AddMonoid.End M, (R - 1) * V = p ∧ V * (R - 1) = p := by
  let V : AddMonoid.End M := -∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, R ^ i
  refine ⟨V,?_,?_⟩
  · unfold V
    rw [mul_neg,Finset.mul_sum]
    simp only [mul_geom_sum, Finset.sum_sub_distrib,h]
    simp
  · unfold V
    rw [neg_mul,Finset.sum_mul]
    simp only [geom_sum_mul, Finset.sum_sub_distrib,h]
    simp

variable (p a : ℕ) [hp : Fact p.Prime]
def rot : Indices p a := generator (p^(a+1)) ^ (p^a)

def block (M : Type) [AddCommGroup M] : AddMonoid.End (Points p a M) :=
  1 - shift (LastStep p a) M (rot p a)⁻¹

theorem block_apply (x : Points p a M) (i : Indices p a) :
    (block p a M x).val i = x.val i - x.val ((rot p a)⁻¹ * i) := rfl

theorem block_rel :
    ∃ V : AddMonoid.End (Points p a M),
      block p a M * V = p ∧ V * block p a M = p := by
  let S := shift (LastStep p a) M
  let R := S (rot p a)
  let W := S (rot p a)⁻¹
  have eq : R = root p a M ^ (p^a) := map_pow S _ _
  obtain ⟨U,hu,hu'⟩ := geometric (polynomial p a M)
  rw [← eq] at hu hu'
  have wr : W * R = 1 := by
    rw [show W * R = S ((rot p a)⁻¹ * rot p a) from (map_mul _ _ _).symm,
      inv_mul_cancel,map_one]
  have rw' : R * W = 1 := by
    rw [show R * W = S (rot p a * (rot p a)⁻¹) from (map_mul _ _ _).symm,
      mul_inv_cancel,map_one]
  have eq' : block p a M = 1 - W := rfl
  have comm : Commute R U := by
    rw [sub_mul,one_mul] at hu
    rw [mul_sub,mul_one] at hu'
    exact sub_left_inj.mp (hu.trans hu'.symm)
  refine ⟨R * U,?_,?_⟩
  · rw [eq',← mul_assoc,sub_mul,one_mul,wr,hu]
  · rw [eq',comm.eq,mul_assoc,mul_sub,mul_one,rw',hu']

theorem block_surj (h : Surjective (fun x : Points p a M => p • x)) :
    Surjective (block p a M) := by
  obtain ⟨V,hv,_⟩ := block_rel (M := M) p a
  intro x
  obtain ⟨y,rfl⟩ := h x
  exact ⟨V y,DFunLike.congr_fun hv y⟩

theorem block_killed {x : Points p a M} (h : block p a M x = 0) : p • x = 0 := by
  obtain ⟨V,_,hv⟩ := block_rel (M := M) p a
  exact (DFunLike.congr_fun hv x).symm.trans (by rw [end_mul,h,map_zero])

theorem block_stable (ρ : DiscreteAction G M) (φ : G →* Indices p a) (hc : IsLocallyConstant φ) :
    (twist (LastStep p a) ρ φ hc).stable (block p a M) :=
  fun g => (Commute.one_right _).sub_right (shift_stable (LastStep p a) ρ φ hc _ g)

theorem block_commute : Commute (block p a M) (delta p a M) := by
  have c : Commute (shift (LastStep p a) M (rot p a)⁻¹) (root p a M) :=
    (Commute.all _ _).map (shift (LastStep p a) M)
  exact ((Commute.one_left _).sub_left c).sub_right (Commute.one_right _)

end MRScout.Normal
#print axioms MRScout.Normal.first
#print axioms MRScout.Normal.block_rel
#print axioms MRScout.Normal.block_commute
