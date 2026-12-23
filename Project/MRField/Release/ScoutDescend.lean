import MRField.Release.ScoutQuotient

/-!
# Pairing after division by the stationary radical

To evaluate at level r lift x by c parameter steps and lift y along the
quotient. Both choices are independent. One extra interval of length c
suffices for the entire construction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5100
namespace MRScout.Descend
open MRField MRScout.Tower MRScout.Reduction Function
open scoped Classical
variable {M N Z : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    {D : AddMonoid.End M} {F : AddMonoid.End N} {c : ℕ} {P : Family D Z}
    (f : Cover P F c) {r : ℕ}

def value (r : ℕ) (x : M) (y : N) :=
  P.b (r+c) ((level.surj D c P.onto x).choose) ((f.onto y).choose)

theorem lifted {x u : M} (hx : (D^r) x = 0) (hu : (D^c) u = x) :
    (D^(r+c)) u = 0 := by rw [pow_add,end_mul,hu,hx]

theorem evaluate (x : M) (y : N) (hx : (D^r) x = 0) (hy : (F^r) y = 0)
    (u v : M) (hu : (D^c) u = x) (hv : f.q v = y) :
    value f r x y = P.b (r+c) u v := by
  obtain ⟨u',hu'⟩ : ∃ z, (D^c) z = x ∧ value f r x y = P.b (r+c) z ((f.onto y).choose) :=
    ⟨_,(level.surj D c P.onto x).choose_spec,rfl⟩
  let v' := (f.onto y).choose
  have hv' : f.q v' = y := (f.onto y).choose_spec
  have kv : (F^r) (f.q v) = 0 := by rw [hv,hy]
  have ku' := lifted hx hu'.1
  have hu₀ : (D^c) (u'-u) = 0 := by rw [map_sub,hu'.1,hu,sub_self]
  have hv₀ : f.q (v'-v) = 0 := by rw [map_sub,hv',hv,sub_self]
  have kv₀ : (D^(r+c)) (v'-v) = 0 := high f (by rw [hv₀,map_zero])
  calc
    _ = P.b (r+c) u' ((v'-v)+v) := by rw [sub_add_cancel];exact hu'.2
    _ = P.b (r+c) u' v := by
      rw [P.right _ _ _ _ ku' kv₀ (high f kv),test f ku' _ hv₀,zero_add]
    _ = P.b (r+c) ((u'-u)+u) v := by rw [sub_add_cancel]
    _ = _ := by
      rw [P.left _ _ _ _ (up (Nat.le_add_left _ _) hu₀) (lifted hx hu) (high f kv),
        annihilate f _ hu₀ _ kv,zero_add]

theorem left (x x' : M) (y : N)
    (hx : (D^r) x = 0) (hx' : (D^r) x' = 0) (hy : (F^r) y = 0) :
    value f r (x+x') y = value f r x y + value f r x' y := by
  obtain ⟨u,rfl⟩ := level.surj D c P.onto x
  obtain ⟨u',rfl⟩ := level.surj D c P.onto x'
  obtain ⟨v,rfl⟩ := f.onto y
  rw [evaluate f _ _ (by rw [map_add,hx,hx',add_zero]) hy (u+u') v (map_add _ _ _) rfl,
    evaluate f _ _ hx hy u v rfl rfl,evaluate f _ _ hx' hy u' v rfl rfl]
  exact P.left _ _ _ _ (lifted hx rfl) (lifted hx' rfl) (high f hy)

theorem right (x : M) (y y' : N)
    (hx : (D^r) x = 0) (hy : (F^r) y = 0) (hy' : (F^r) y' = 0) :
    value f r x (y+y') = value f r x y + value f r x y' := by
  obtain ⟨u,rfl⟩ := level.surj D c P.onto x
  obtain ⟨v,rfl⟩ := f.onto y
  obtain ⟨v',rfl⟩ := f.onto y'
  rw [evaluate f _ _ hx (by rw [map_add,hy,hy',add_zero]) u (v+v') rfl (map_add _ _ _),
    evaluate f _ _ hx hy u v rfl rfl,evaluate f _ _ hx hy' u v' rfl rfl]
  exact P.right _ _ _ _ (lifted hx rfl) (high f hy) (high f hy')

def dual (r : ℕ) : level F r →+ (level D r →+ Z) :=
  AddMonoidHom.mk'
    (fun y => AddMonoidHom.mk' (fun x => value f r x.val y.val)
      (fun x z => left f _ _ _ x.property z.property y.property))
    (fun y z => AddMonoidHom.ext fun x => right f _ _ _ x.property y.property z.property)

theorem nondegenerate (y : N) (hy : (F ^ r) y = 0)
    (h : ∀ x, (D ^ r) x = 0 → value f r x y = 0) : y = 0 := by
  obtain ⟨v,rfl⟩ := f.onto y
  apply (killed f _).mpr
  rw [← stabilize P f.bound (Nat.le_add_left c r)]
  refine ⟨high f hy,fun u hu => ?_⟩
  exact (evaluate f _ _ (down hu) hy u v rfl rfl).symm.trans (h _ (down hu))

theorem injective (r : ℕ) : Injective (dual f r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  exact Subtype.ext (nondegenerate f y.val y.property
    (fun x hx => DFunLike.congr_fun h (⟨x,hx⟩ : level D r)))

theorem balance (x : M) (y : N) (hx : (D^r) x = 0) (hy : (F^r) y = 0) :
    value f r (D x) y = value f r x (F y) := by
  obtain ⟨u,rfl⟩ := level.surj D c P.onto x
  obtain ⟨v,rfl⟩ := f.onto y
  have eq : (D^c) (D u) = D ((D^c) u) := by
    rw [← end_mul,← pow_succ D c,pow_succ' D c,end_mul]
  rw [evaluate f _ _ (shift hx) hy (D u) v eq rfl,
    evaluate f _ _ hx (shift hy) u (D v) rfl (f.comm _)]
  exact P.balance _ _ _ (lifted hx rfl) (high f hy)

theorem step (x : M) (y : N) (hx : (D^(r+1)) x = 0) (hy : (F^r) y = 0) :
    value f (r+1) x y = value f r (D x) y := by
  obtain ⟨u,rfl⟩ := level.surj D c P.onto x
  obtain ⟨v,rfl⟩ := f.onto y
  have eq : (D^c) (D u) = D ((D^c) u) := by
    rw [← end_mul,← pow_succ D c,pow_succ' D c,end_mul]
  have hk : (D^r) (D ((D^c) u)) = 0 := by rw [← end_mul,← pow_succ D r,hx]
  rw [evaluate f _ _ hx (up (Nat.le_succ _) hy) u v rfl rfl,
    evaluate f _ _ hk hy (D u) v eq rfl,Nat.add_right_comm r 1 c]
  exact P.step _ _ _ (by rw [Nat.add_right_comm r c 1];exact lifted hx rfl) (high f hy)

end MRScout.Descend
#print axioms MRScout.Descend.injective
#print axioms MRScout.Descend.balance
#print axioms MRScout.Descend.step
