import MRField.Release.ScoutProduct

/-!
# Independence of both preimages

Transferring a power of T - 1 across the product amounts to
transferring T by reindexing. After the last transfer the second
argument is constant on each block. No perfectness is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400
namespace MRScout.Normal
open MRField Orbit DiscreteAction Function
open scoped Classical
variable {M Z : Type} [AddCommGroup M] [AddCommGroup Z] {b : M → M → Z}
  {p a r n : ℕ} [hp : Fact p.Prime]
local notation "V" => Points p a M
local notation "D" => delta p a M
local notation "B" => block p a M
local notation "T" => root p a M

theorem block_fixed (y : V) (hy : B y = 0) (t : LastStep p a) :
    shift (LastStep p a) M t.val y = y := by
  let S := shift (LastStep p a) M
  have e : S (rot p a)⁻¹ y = y := (sub_eq_zero.mp hy).symm
  have fix : S (rot p a) y = y := by
    calc
      _ = S (rot p a) (S (rot p a)⁻¹ y) := by rw [e]
      _ = y := by rw [← end_mul,← map_mul,mul_inv_cancel,map_one]; rfl
  have mem : t.val ∈ Submonoid.powers (rot p a) := by
    rw [mem_powers_iff_mem_zpowers,rot, ← last_group p a]
    exact t.property
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp mem
  change S t.val y = y
  rw [← hj,map_pow]
  clear hj
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih => rw [pow_succ (S (rot p a)) j,end_mul,fix,ih]

theorem moved_zero {x : V} (hx : n • x = 0) (u : AddMonoid.End V) : n • u x = 0 := by
  rw [← map_nsmul,hx,map_zero]

theorem power_zero (hb : Form n b) (x y : V) (hx : n • x = 0) (hy : n • y = 0)
    (h : B ((D ^ r) y) = 0) : total b ((D ^ r) x) y = 0 := by
  induction r generalizing x y with
  | zero =>
    rw [pow_zero] at h ⊢
    exact fixed_total hb x y hx hy (block_fixed y h)
  | succ r ih =>
    rw [pow_succ D r,end_mul] at h
    rw [pow_succ' D r,end_mul]
    have comm : Commute T D := (Commute.refl _).sub_right (Commute.one_right _)
    have e : (D ^ r) (T x) = T ((D ^ r) x) :=
      DFunLike.congr_fun (comm.pow_right r).symm.eq x
    have prior := ih (T x) (D y) (moved_zero hx T) (moved_zero hy D) h
    rw [e] at prior
    have hu := moved_zero hx (D ^ r)
    have hv := moved_zero hu T
    change total b (T ((D ^ r) x) - (D ^ r) x) y = 0
    change total b (T ((D ^ r) x)) (T y - y) = 0 at prior
    have tr : total b (T ((D ^ r) x)) (T y) = total b ((D ^ r) x) y :=
      translate _ _ _
    rw [right_sub hb _ _ _ hv (moved_zero hy T) hy,tr] at prior
    rw [left_sub hb _ _ _ hv hu hy,← sub_eq_zero.mp prior,sub_self]

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ρ : DiscreteAction G (Points p a M)}

theorem first_kill (f : First ρ D n r) (x : V) (hx : (D ^ r) (f.H x) = 0) :
    n • x = 0 :=
  (DFunLike.congr_fun f.left x).symm.trans hx

theorem second_kill (y : V) (hy : p^r • B y = 0) : p^(r+1) • y = 0 := by
  rw [pow_succ' p r,mul_smul]
  exact block_killed p a (by rw [map_nsmul,hy])

theorem preimage (f : First ρ D n r)
    (hs : Surjective (fun x : V => n • x)) (z : V) (hz : f.H z = 0) :
    ∃ w : V, n • w = 0 ∧ (D ^ r) w = z := by
  obtain ⟨v,hv⟩ := hs z
  refine ⟨f.H v,?_,(DFunLike.congr_fun f.left v).trans hv⟩
  rw [← map_nsmul]
  exact (congrArg f.H hv).trans hz

theorem independent (hb : Form n b) (f : First ρ D n r)
    (hs : Surjective (fun x : V => n • x))
    (x y x' y' : V) (hx : n • x = 0) (hy : n • y = 0)
    (hx' : n • x' = 0) (hy' : n • y' = 0)
    (bound : (D ^ r) (B y) = 0)
    (same : f.H x = f.H x') (same' : B y = B y') :
    total b x y = total b x' y' := by
  refine Eq.trans (b := total b x' y) ?_ ?_
  · rw [← sub_eq_zero,← left_sub hb _ _ _ hx hx' hy]
    obtain ⟨w,hw,e⟩ := preimage f hs (x-x') (by rw [map_sub,same,sub_self])
    rw [← e]
    exact power_zero hb w y hw hy ((DFunLike.congr_fun ((block_commute (M := M) p a).pow_right r).eq y).trans bound)
  · rw [← sub_eq_zero,← right_sub hb _ _ _ hx' hy hy']
    exact fixed_total hb _ _ hx' (by rw [smul_sub,hy,hy',sub_zero])
      (block_fixed _ (by rw [map_sub,same',sub_self]))

end MRScout.Normal
#print axioms MRScout.Normal.block_fixed
#print axioms MRScout.Normal.power_zero
#print axioms MRScout.Normal.independent
