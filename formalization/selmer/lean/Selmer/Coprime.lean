import Selmer.Frobenius

/-!
# Joint values of cocycles for a prime-to-characteristic residual image

The auxiliary abelian quotient may have order divisible by the characteristic.
Only the order of the linear image is inverted. We express vanishing of H¹ and
independence of classes directly on inhomogeneous cocycles. The two parts of
the joint-image lemma in `image-removal.tex` are `h1_joint` (using `no_fixed`)
and `joint_values`. The abelian factor can be any product of abelian quotients.

In the plane, complex conjugation in an eigenbasis gives the two coordinate
projections. Simplicity then lets us move each coordinate into the opposite
line. This recovers the submodule test of `Translation.residual_full` without
requiring any unipotent in the image.

The finite group calculation `uniform_of_surjective` allows a conditioning
event determined by both factors of the joint image. The final theorem
`translate` combines the residual result with the scalar actions on the
lifted module, nilpotent lifting, and the corrected Frobenius translation.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Coprime
open Translation

variable {K V Γ G J A ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Group Γ] [Group G] [Group J] [CommGroup A]

section Averaging

variable (L : Γ →* Module.End K V)

/-- Average the cocycle on the linear image, with the sign convention
`d w g = L g w - w`. -/
theorem average [Fintype Γ] (order : (Fintype.card Γ : K) ≠ 0)
    (x : Γ → V) (cocycle : ∀ g h, x (g*h) = x g + L g (x h)) :
    ∃ w, ∀ g, x g = L g w - w := by
  let S := ∑ g, x g
  let q := (Fintype.card Γ : K)
  refine ⟨-(q⁻¹ • S), fun g => ?_⟩
  have eq : q • x g + L g S = S := by
    have e : ∑ h, x (g*h) = ∑ h, x h := Equiv.sum_comp (Equiv.mulLeft g) x
    simp only [cocycle, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at e
    simpa only [q, S, Nat.cast_smul_eq_nsmul, map_sum] using e
  have h : S - L g S = q • x g := sub_eq_of_eq_add eq.symm
  rw [map_neg, map_smul, neg_sub_neg, ← smul_sub, h, inv_smul_smul₀ order]

/-- Inflation in degree one on representatives. A cocycle zero on the
kernel of the quotient has a unique value on each fibre. -/
theorem descend (π : G →* J) (onto : Function.Surjective π)
    (p : J →* Γ) (x : G → V)
    (cocycle : ∀ g h, x (g*h) = x g + L (p (π g)) (x h))
    (zero : ∀ u ∈ π.ker, x u = 0) :
    ∃ y : J → V, (∀ j k, y (j*k) = y j + L (p j) (y k)) ∧ ∀ g, y (π g) = x g := by
  choose s hs using onto
  have eq (g : G) : x (s (π g)) = x g := by
    have hk : g⁻¹ * s (π g) ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
    have h := cocycle g (g⁻¹ * s (π g))
    rw [mul_inv_cancel_left, zero _ hk, map_zero, add_zero] at h
    exact h
  refine ⟨fun j => x (s j), ?_, eq⟩
  intro j k
  have h := eq (s j * s k)
  rw [map_mul, hs, hs, cocycle, hs] at h
  exact h

/-- The kernel acts trivially. Its centrality makes every cocycle value
there invariant. Only after killing this kernel do we divide by a group order. -/
theorem h1_central [Fintype Γ] (order : (Fintype.card Γ : K) ≠ 0)
    (fixed : ∀ v, (∀ g, L g v = v) → v = 0)
    (p : J →* Γ) (onto : Function.Surjective p)
    (central : ∀ d ∈ p.ker, ∀ j, d * j = j * d)
    (x : J → V) (cocycle : ∀ j k, x (j*k) = x j + L (p j) (x k)) :
    ∃ w, ∀ j, x j = L (p j) w - w := by
  have zero (d : J) (hd : d ∈ p.ker) : x d = 0 := by
    apply fixed
    intro g
    obtain ⟨j,rfl⟩ := onto g
    have eq := congrArg x (central d hd j)
    rw [cocycle, cocycle, MonoidHom.mem_ker.mp hd, map_one, Module.End.one_apply,
      add_comm (x d)] at eq
    exact (add_left_cancel eq).symm
  obtain ⟨y,hy,he⟩ := descend L p onto (MonoidHom.id Γ) x cocycle zero
  obtain ⟨w,hw⟩ := average L order y hy
  exact ⟨w,fun j => (he j).symm.trans (hw (p j))⟩

/-- The linear projection from the actual joint image. The second factor
can package any family of abelian characters. -/
def projection (π : G →* Γ) (χ : G →* A) : (π.prod χ).range →* Γ :=
  (MonoidHom.fst Γ A).comp (π.prod χ).range.subtype

theorem central_kernel (π : G →* Γ) (χ : G →* A)
    (d : (π.prod χ).range) (hd : d ∈ (projection π χ).ker)
    (j : (π.prod χ).range) : d*j = j*d := by
  change d.val.1 = 1 at hd
  refine Subtype.ext (Prod.ext ?_ (mul_comm d.val.2 j.val.2))
  change d.val.1 * j.val.1 = j.val.1 * d.val.1
  rw [hd, one_mul, mul_one]

/-- H¹ of the joint image vanishes, even for an auxiliary p-group. -/
theorem h1_joint [Fintype Γ] (order : (Fintype.card Γ : K) ≠ 0)
    (fixed : ∀ v, (∀ g, L g v = v) → v = 0)
    (π : G →* Γ) (onto : Function.Surjective π) (χ : G →* A)
    (x : (π.prod χ).range → V)
    (cocycle : ∀ j k, x (j*k) = x j + L (projection π χ j) (x k)) :
    ∃ w, ∀ j, x j = L (projection π χ j) w - w := by
  apply h1_central L order fixed _ _ (central_kernel π χ) x cocycle
  intro g
  obtain ⟨u,rfl⟩ := onto g
  exact ⟨(π.prod χ).rangeRestrict u,rfl⟩

/-- Restriction to the common kernel is injective on H¹. -/
theorem restrict_injective [Fintype Γ] (order : (Fintype.card Γ : K) ≠ 0)
    (fixed : ∀ v, (∀ g, L g v = v) → v = 0)
    (π : G →* Γ) (onto : Function.Surjective π) (χ : G →* A)
    (x : G → V) (cocycle : ∀ g h, x (g*h) = x g + L (π g) (x h))
    (zero : ∀ u ∈ (π.prod χ).ker, x u = 0) :
    ∃ w, ∀ g, x g = L (π g) w - w := by
  let q := (π.prod χ).rangeRestrict
  have hq : ∀ u ∈ q.ker, x u = 0 := by
    intro u hu
    exact zero u (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hu)))
  obtain ⟨y,hy,he⟩ := descend L q (π.prod χ).rangeRestrict_surjective
    (projection π χ) x cocycle hq
  obtain ⟨w,hw⟩ := h1_joint L order fixed π onto χ y hy
  exact ⟨w,fun g => (he g).symm.trans (hw (q g))⟩

end Averaging

section Plane

variable (L : Γ →* Module.End K (K × K))

/-- Usual irreducibility, stated on invariant linear subspaces. -/
def SimplePlane : Prop :=
  ∀ W : Submodule K (K × K), (∀ g, ∀ v ∈ W, L g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- In the eigenbasis of complex conjugation, its action is (1, -1). -/
def SplitInvolution : Prop :=
  ∃ c : Γ, ∀ v, L c v = (v.1, -v.2)

private theorem zero_of_neg {t : K} (half : t + t = 1) {a : K} (ha : -a = a) :
    a = 0 := by
  have h : a + a = 0 := by simpa only [ha] using neg_add_cancel a
  calc
    a = (t+t) * a := by rw [half, one_mul]
    _ = t * (a + a) := by rw [add_mul, mul_add]
    _ = 0 := by rw [h, mul_zero]

/-- Equivariant endomorphisms are scalars. Commuting with complex
conjugation supplies an eigenvector over the ground field. -/
theorem equivariant_scalar (simple : SimplePlane L) (split : SplitInvolution L)
    {t : K} (half : t + t = 1)
    (D : Module.End K (K × K)) (comm : ∀ g v, D (L g v) = L g (D v)) :
    ∃ a : K, ∀ v, D v = a • v := by
  obtain ⟨c,hc⟩ := split
  let e : K × K := (1,0)
  let a := (D e).1
  have he : L c e = e := by simp [hc, e]
  have h := comm c e
  rw [he,hc] at h
  have hz : (D e).2 = 0 := zero_of_neg half (congrArg Prod.snd h.symm)
  let W := LinearMap.ker (D - a • (1 : Module.End K (K × K)))
  have mem (v : K × K) : v ∈ W ↔ D v = a • v := by
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have stable (g : Γ) (v : K × K) (hv : v ∈ W) : L g v ∈ W := by
    rw [mem, comm, (mem v).mp hv, map_smul]
  rcases simple W stable with hW | hW
  · have hmem : e ∈ W := (mem e).mpr (Prod.ext (mul_one a).symm
      (hz.trans (mul_zero a).symm))
    rw [hW, Submodule.mem_bot] at hmem
    exact (one_ne_zero (congrArg Prod.fst hmem : (1 : K) = 0)).elim
  · refine ⟨a, fun v => (mem v).mp ?_⟩
    rw [hW]
    exact Submodule.mem_top

/-- In particular the determinant kernel is nontrivial. This argument
works for any homomorphism into an abelian group. -/
theorem abelian_kernel (simple : SimplePlane L) (split : SplitInvolution L)
    {t : K} (half : t + t = 1) (det : Γ →* A) :
    ∃ g : Γ, det g = 1 ∧ g ≠ 1 := by
  by_contra! h
  obtain ⟨c,hc⟩ := split
  have central (g : Γ) : c * g = g * c := by
    apply mul_inv_eq_one.mp
    apply h
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (det c), mul_inv_cancel]
  have comm (g : Γ) (v : K × K) : L c (L g v) = L g (L c v) := by
    change (L c * L g) v = (L g * L c) v
    rw [← map_mul, central, map_mul]
  obtain ⟨a,ha⟩ := equivariant_scalar L simple ⟨c,hc⟩ half (L c) comm
  have h₁ : (1 : K) = a := by
    simpa [hc] using congrArg Prod.fst (ha (1,0))
  have h₂ : -(1 : K) = a := by
    simpa [hc] using congrArg Prod.snd (ha (0,1))
  exact one_ne_zero (zero_of_neg half (h₂.trans h₁.symm))

theorem no_fixed (simple : SimplePlane L) (split : SplitInvolution L)
    {t : K} (half : t + t = 1) (v : K × K) (hv : ∀ g, L g v = v) : v = 0 := by
  let W : Submodule K (K × K) :=
    { carrier := {w | ∀ g, L g w = w}
      zero_mem' := fun _ => map_zero _
      add_mem' := fun h k g => by rw [map_add, h g, k g]
      smul_mem' := fun r _ h g => by rw [map_smul, h g] }
  have stable (g : Γ) (w : K × K) (hw : w ∈ W) : L g w ∈ W := by
    rw [show L g w = w from hw g]
    exact hw
  rcases simple W stable with h | h
  · have hm : v ∈ W := hv
    rwa [h, Submodule.mem_bot] at hm
  obtain ⟨c,hc⟩ := split
  have hm : ((0,1) : K × K) ∈ W := h.symm ▸ Submodule.mem_top
  have eq : -(1 : K) = 1 := congrArg Prod.snd ((hc (0,1)).symm.trans (hm c))
  exact (one_ne_zero (zero_of_neg half eq)).elim

/-- For any fixed list of scalars, the vectors that can accompany that
list in the tuple submodule form a subrepresentation. -/
theorem transfer_line (simple : SimplePlane L) (W : Submodule K (ι → K × K))
    (stable : ∀ g, ∀ v ∈ W, (fun i => L g (v i)) ∈ W)
    (r : ι → K) (v : K × K) (hv : v ≠ 0) (mem : (fun i => r i • v) ∈ W)
    (w : K × K) : (fun i => r i • w) ∈ W := by
  let T : (K × K) →ₗ[K] (ι → K × K) :=
    { toFun := fun z i => r i • z
      map_add' := fun _ _ => funext fun _ => smul_add _ _ _
      map_smul' := fun a _ => funext fun i => smul_comm (r i) a _ }
  have inv (g : Γ) (z : K × K) (hz : z ∈ W.comap T) : L g z ∈ W.comap T := by
    have e : T (L g z) = fun i => L g (T z i) := funext fun i => (map_smul (L g) (r i) z).symm
    rw [Submodule.mem_comap, e]
    exact stable g (T z) hz
  have hm : v ∈ W.comap T := mem
  change w ∈ W.comap T
  rcases simple _ inv with h | h
  · rw [h, Submodule.mem_bot] at hm
    exact (hv hm).elim
  · rw [h]
    exact Submodule.mem_top

/-- A proper invariant submodule of copies of the plane admits a nonzero
coordinate relation. The two shears here act on submodules only. -/
theorem full [Fintype ι] (simple : SimplePlane L) (split : SplitInvolution L)
    {t : K} (half : t + t = 1) (W : Submodule K (ι → K × K))
    (stable : ∀ g, ∀ v ∈ W, (fun i => L g (v i)) ∈ W)
    (indep : ∀ a : ι → K, (∀ v ∈ W, ∑ i, a i • v i = 0) → a = 0) : W = ⊤ := by
  obtain ⟨c,hc⟩ := split
  have first (v : ι → K × K) (hv : v ∈ W) : (fun i => (v i).1 • ((1,0) : K × K)) ∈ W := by
    have e : (fun i => (v i).1 • ((1,0) : K × K)) =
        t • (v + fun i => L c (v i)) := by
      funext i
      apply Prod.ext
      · simp only [Prod.smul_fst, smul_eq_mul, mul_one, Pi.smul_apply, Pi.add_apply,
          Prod.fst_add, hc, mul_add, ← add_mul, half, one_mul]
      · simp [hc]
    rw [e]
    exact W.smul_mem _ (W.add_mem hv (stable c v hv))
  have second (v : ι → K × K) (hv : v ∈ W) : (fun i => (v i).2 • ((0,1) : K × K)) ∈ W := by
    have e : (fun i => (v i).2 • ((0,1) : K × K)) =
        v - fun i => (v i).1 • ((1,0) : K × K) := by
      funext i
      apply Prod.ext <;> simp
    rw [e]
    exact W.sub_mem hv (first v hv)
  refine residual_full W ?_ ?_ indep
  · intro v hv
    have h := transfer_line L simple W stable (fun i => (v i).2) (0,1)
      (by simp) (second v hv) (1,0)
    have e : upper v = v + fun i => (v i).2 • ((1,0) : K × K) := by
      funext i
      apply Prod.ext <;> simp [upper]
    rw [e]
    exact W.add_mem hv h
  · intro v hv
    have h := transfer_line L simple W stable (fun i => (v i).1) (1,0)
      (by simp) (first v hv) (0,1)
    have e : lower v = v + fun i => (v i).1 • ((0,1) : K × K) := by
      funext i
      apply Prod.ext <;> simp [lower]
    rw [e]
    exact W.add_mem hv h

/-- A translation along a nonzero fixed vector cannot occur in a linear
image of order prime to the characteristic. Over each translate of the
pair (w,x), read the coordinate of x along w. Right multiplication by g
would increase this coordinate by one everywhere. -/
theorem no_shear [Fintype Γ] (order : (Fintype.card Γ : K) ≠ 0)
    (g : Γ) (w x : K × K) (hw : L g w = w) (hx : L g x = x + w) : w = 0 := by
  classical
  by_contra hn
  let read (a b : K × K) := if a.1 = 0 then b.2 / a.2 else b.1 / a.1
  have step (a b : K × K) (ha : a ≠ 0) : read a (b + a) = read a b + 1 := by
    by_cases h : a.1 = 0
    · have h' : a.2 ≠ 0 := fun e => ha (Prod.ext h e)
      simp [read, h, add_div, div_self h']
    · simp [read, h, add_div, div_self h]
  let y (u : Γ) := read (L u w) (L u x)
  have move (u : Γ) : y (u*g) = y u + 1 := by
    have hu : L u w ≠ 0 := by
      intro he
      apply hn
      have e := congrArg (L u⁻¹) he
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_zero] at e
      exact e
    simp only [y, map_mul, Module.End.mul_apply, hw, hx, map_add, step _ _ hu]
  have h : ∑ u, y (u*g) = ∑ u, y u := Equiv.sum_comp (Equiv.mulRight g) y
  simp only [move, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  exact order (add_left_cancel (h.trans (add_zero _).symm))

/-- An element preserving the standard alternating form (determinant
one) and fixing a nonzero vector must act trivially. Thus the width on
the determinant kernel is always zero or two. -/
theorem width_dichotomy [Fintype Γ] (order : (Fintype.card Γ : K) ≠ 0) (g : Γ)
    (det : ∀ v x, (L g v).1 * (L g x).2 - (L g v).2 * (L g x).1 =
      v.1 * x.2 - v.2 * x.1) :
    (∀ v, L g v = v → v = 0) ∨ L g = 1 := by
  by_cases h : ∀ v, L g v = v → v = 0
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨v,hv,hne⟩ := h
  apply LinearMap.ext
  intro x
  let w := L g x - x
  have rel : v.1 * w.2 = v.2 * w.1 := by
    have e := det v x
    rw [hv, sub_eq_sub_iff_sub_eq_sub] at e
    simpa only [w, Prod.snd_sub, Prod.fst_sub, mul_sub] using e
  have hw : L g w = w := by
    have cancel (a b : K) (ha : a ≠ 0) (hab : a • w = b • v) : L g w = w := by
      have e : a • L g w = a • w := by rw [← map_smul, hab, map_smul, hv]
      exact (smul_right_injective _ ha) e
    by_cases h₁ : v.1 = 0
    · refine cancel v.2 w.2 (fun h₂ => hne (Prod.ext h₁ h₂)) ?_
      exact Prod.ext (rel.symm.trans (mul_comm _ _)) (mul_comm _ _)
    · exact cancel v.1 w.1 h₁ (Prod.ext (mul_comm _ _) (rel.trans (mul_comm _ _)))
  exact sub_eq_zero.mp (no_shear L order g w x hw (by rw [add_comm, sub_add_cancel]))

/-- For a faithful image the nonidentity determinant-one elements
are exactly the silent ones. In the irreducible case this set is nonempty. -/
theorem silent_elements [Fintype Γ] (order : (Fintype.card Γ : K) ≠ 0)
    (simple : SimplePlane L) (split : SplitInvolution L)
    {t : K} (half : t + t = 1) (faithful : Function.Injective L)
    (det : Γ →* A) (preserve : ∀ g, det g = 1 → ∀ v x,
      (L g v).1 * (L g x).2 - (L g v).2 * (L g x).1 = v.1 * x.2 - v.2 * x.1) :
    (∀ g, det g = 1 → ((∀ v, L g v = v → v = 0) ↔ g ≠ 1)) ∧
    ∃ g, det g = 1 ∧ ∀ v, L g v = v → v = 0 := by
  have iff_ne (g : Γ) (hg : det g = 1) : (∀ v, L g v = v → v = 0) ↔ g ≠ 1 := by
    constructor
    · rintro h rfl
      have eq := h (1,0) (by rw [map_one, Module.End.one_apply])
      exact one_ne_zero (congrArg Prod.fst eq : (1 : K) = 0)
    · intro h
      exact (width_dichotomy L order g (preserve g hg)).resolve_right fun eq =>
        h (faithful (eq.trans (map_one L).symm))
  obtain ⟨g,hg,hn⟩ := abelian_kernel L simple split half det
  exact ⟨iff_ne, g, hg, (iff_ne g hg).mpr hn⟩

end Plane

section Values

private theorem additive_one (x : J → V) (add : ∀ u v, x (u*v) = x u + x v) :
    x 1 = 0 := by
  have e := add 1 1
  rw [one_mul] at e
  exact add_left_cancel (show x 1 + x 1 = x 1 + 0 by rw [← e, add_zero])

/-- For a prime field, any additive tuple image is already a subspace. -/
def additiveImage (prime : ∀ a : K, ∃ n : ℕ, (n : K) = a)
    (x : J → V) (add : ∀ u v, x (u*v) = x u + x v) : Submodule K V where
  carrier := Set.range x
  zero_mem' := ⟨1, additive_one x add⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u*v, add u v⟩
  smul_mem' := by
    rintro a _ ⟨u,rfl⟩
    obtain ⟨n,rfl⟩ := prime a
    refine ⟨u ^ n, ?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    induction n with
    | zero => rw [pow_zero, zero_smul, additive_one x add]
    | succ n ih => rw [pow_succ, add, ih, succ_nsmul]

/-- On a kernel that acts trivially, conjugation moves every tuple
coordinate by the same action. Works before and after reduction. -/
theorem conj_kernel {W : Type*} [AddCommGroup W] (q : G →* J)
    (D : G → W → W) (X : G → ι → W)
    (cocycle : ∀ g h i, X (g*h) i = X g i + D g (X h i))
    (trivial : ∀ u : q.ker, ∀ w, D u.val w = w)
    (u : q.ker) (g : G) : ∃ v : q.ker, X v.val = fun i => D g (X u.val i) := by
  let v : q.ker := ⟨g * u.val * g⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp u.property,
      map_inv, mul_one, mul_inv_cancel]⟩
  have eq : v.val * g = g * u.val := inv_mul_cancel_right _ _
  refine ⟨v, ?_⟩
  funext i
  have h := congrArg (fun z => X z i) eq
  dsimp only at h
  rw [cocycle v.val g i, cocycle g u.val i, trivial, add_comm (X g i)] at h
  exact add_right_cancel h

variable (L : Γ →* Module.End K (K × K)) (π : G →* Γ) (χ : G →* A)
    (X : G → ι → K × K)
    (cocycle : ∀ g h i, X (g*h) i = X g i + L (π g) (X h i))

include cocycle in
theorem add_kernel (u : (π.prod χ).ker) (g : G) :
    X (u.val * g) = X u.val + X g := by
  have hu : π u.val = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp u.property)
  funext i
  rw [cocycle, hu, map_one, Module.End.one_apply, Pi.add_apply]

variable [Fintype Γ] [Fintype ι]

include cocycle in
/-- Joint values lemma. An arbitrary abelian quotient may be prescribed
alongside the linear image. Independence is taken modulo all global
coboundaries, before restricting to the common kernel. -/
theorem joint_values (prime : ∀ a : K, ∃ n : ℕ, (n : K) = a)
    (order : (Fintype.card Γ : K) ≠ 0) (onto : Function.Surjective π)
    (simple : SimplePlane L) (split : SplitInvolution L)
    {t : K} (half : t + t = 1)
    (indep : ∀ a : ι → K, (∃ w, ∀ g, combine a X g = L (π g) w - w) → a = 0) :
    Function.Surjective (fun u : (π.prod χ).ker => X u.val) := by
  let W := additiveImage prime (fun u : (π.prod χ).ker => X u.val)
    (fun u v => add_kernel L π χ X cocycle u v.val)
  have top : W = ⊤ := by
    apply full L simple split half
    · intro g v hv
      obtain ⟨z,rfl⟩ := onto g
      obtain ⟨u,rfl⟩ := (show ∃ u : (π.prod χ).ker, X u.val = v from hv)
      refine conj_kernel (π.prod χ) (fun g => L (π g)) X cocycle ?_ u z
      intro d w
      have hd : π d.val = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp d.property)
      simp only [hd, map_one, Module.End.one_apply]
    · intro a ha
      apply indep
      apply restrict_injective L order (no_fixed L simple split half) π onto χ
      · intro g h
        simp only [combine, cocycle, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
      · intro u hu
        exact ha (X u) ⟨⟨u,hu⟩,rfl⟩
  intro v
  change v ∈ W
  rw [top]
  exact Submodule.mem_top

/-- A sample specified entirely by the linear and abelian factors, such
as a width condition together with the value of an abelian character. -/
abbrev Sample (P : Γ × A → Prop) := {g : G // P ((π.prod χ) g)}

omit [Fintype Γ] [Fintype ι] in
include cocycle in
/-- Exact uniformity in the finite group model. Translating on the left
by the common kernel preserves the conditioning event. -/
theorem uniform_of_surjective [Fintype (ι → K × K)] {F : Type*} [Field F] [CharZero F]
    (surj : Function.Surjective (fun u : (π.prod χ).ker => X u.val))
    (P : Γ × A → Prop) [Fintype (Sample π χ P)] [Nonempty (Sample π χ P)]
    (f : (ι → K × K) → F) :
    (∑ g : Sample π χ P, f (X g.val)) / (Fintype.card (Sample π χ P) : F) =
      (∑ v, f v) / (Fintype.card (ι → K × K) : F) := by
  have shift (v : ι → K × K) :
      ∑ g : Sample π χ P, f (v + X g.val) = ∑ g : Sample π χ P, f (X g.val) := by
    obtain ⟨u,hu⟩ := surj v
    have move (w : (π.prod χ).ker) (g : Sample π χ P) :
        P ((π.prod χ) (w.val * g.val)) := by
      rw [map_mul, MonoidHom.mem_ker.mp w.property, one_mul]
      exact g.property
    let e : Equiv.Perm (Sample π χ P) :=
      { toFun := fun g => ⟨u.val * g.val, move u g⟩
        invFun := fun g => ⟨u.val⁻¹ * g.val, move u⁻¹ g⟩
        left_inv := fun g => Subtype.ext (inv_mul_cancel_left u.val g.val)
        right_inv := fun g => Subtype.ext (mul_inv_cancel_left u.val g.val) }
    refine Fintype.sum_equiv e _ _ fun g => ?_
    change f (v + X g.val) = f (X (u.val * g.val))
    rw [add_kernel L π χ X cocycle, show X u.val = v from hu]
  have total (g : Sample π χ P) : ∑ v, f (v + X g.val) = ∑ v, f v :=
    Equiv.sum_comp (Equiv.addRight (X g.val)) f
  have eq : (∑ v, ∑ g : Sample π χ P, f (v + X g.val)) =
      ∑ g : Sample π χ P, ∑ v, f (v + X g.val) := Finset.sum_comm
  simp only [shift, total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at eq
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mpr
  rw [mul_comm, eq, mul_comm]

end Values

section Lifting

open Matrix
variable {R W B : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  [CommGroup B] {f : Form R W}

/-- Stability under a generating set of scalars suffices for the full
stability hypothesis in the nilpotent lifting argument. -/
theorem scalar_stable (c : Translation.Cochain f J ι) (S : Set R)
    (generate : Subring.closure S = ⊤)
    (move : ∀ r ∈ S, ∀ u, ∃ v, c.x v = r • c.x u) :
    ∀ r : R, ∀ u, ∃ v, c.x v = r • c.x u := by
  intro r
  have hr : r ∈ Subring.closure S := by rw [generate]; exact Subring.mem_top r
  induction hr using Subring.closure_induction with
  | mem r hr => exact move r hr
  | zero => exact fun _ => ⟨1, by rw [c.x_one, zero_smul]⟩
  | one => exact fun u => ⟨u, by rw [one_smul]⟩
  | add a b _ _ ha hb =>
    intro u
    obtain ⟨v,hv⟩ := ha u
    obtain ⟨w,hw⟩ := hb u
    exact ⟨v*w, by rw [c.x_mul, hv, hw, add_smul]⟩
  | neg a _ ha =>
    intro u
    obtain ⟨v,hv⟩ := ha u
    have eq := c.x_mul v⁻¹ v
    rw [inv_mul_cancel, c.x_one, hv] at eq
    exact ⟨v⁻¹, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left eq.symm⟩
  | mul a b _ _ ha hb =>
    intro u
    obtain ⟨v,hv⟩ := hb u
    obtain ⟨w,hw⟩ := ha v
    exact ⟨w, by rw [hw, hv, MulAction.mul_smul]⟩

omit [StarRing R] in
/-- Coordinatewise reduction errors lie in the ideal multiple of the
whole tuple module. -/
theorem tuple_error [Fintype ι] {I : Ideal R} (x : ι → W)
    (err : ∀ i, x i ∈ I • (⊤ : Submodule R W)) :
    x ∈ I • (⊤ : Submodule R (ι → W)) := by
  classical
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  let T := LinearMap.single R (fun _ : ι => W) i
  change T (x i) ∈ I • (⊤ : Submodule R (ι → W))
  refine Submodule.smul_induction_on (p := fun z => T z ∈ I • (⊤ : Submodule R (ι → W)))
    (err i) ?_ ?_
  · intro a ha v _
    rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro v w hv hw
    rw [map_add]
    exact Submodule.add_mem _ hv hw

variable (π : G →* Γ) (χ : G →* A)
  (c : Frobenius.Cochain f G ι) (trivial : ∀ u : (π.prod χ).ker, c.L u.val = 1)

include trivial in
/-- A scalar action of an inertia element acts on the common kernel by
conjugation. The inertia element itself need not belong to the kernel. -/
theorem scalar_action (r : R) (g : G) (action : ∀ z, c.L g z = r • z)
    (u : (π.prod χ).ker) : ∃ v : (π.prod χ).ker, c.x v.val = r • c.x u.val := by
  obtain ⟨v,hv⟩ := conj_kernel (π.prod χ) (fun y => c.L y) c.x c.x_mul
    (fun y w => by simp only [trivial, Module.End.one_apply]) u g
  exact ⟨v, hv.trans (funext fun _ => action _)⟩

variable [Fintype Γ] [Fintype ι]
  (sim : ∀ u : (π.prod χ).ker, c.χ u.val = 1)
  (S : Set R) (generate : Subring.closure S = ⊤)
  (scalars : ∀ r ∈ S, ∃ g, ∀ z, c.L g z = r • z)
  {I : Ideal R} {n : ℕ} (nil : I ^ n = 0)
  (ρ : W →+ K × K) (ker : ∀ z, ρ z = 0 → z ∈ I • (⊤ : Submodule R W))
  (L : Γ →* Module.End K (K × K))
  (reduce : ∀ g z, ρ (c.L g z) = L (π g) (ρ z))
  (prime : ∀ a : K, ∃ m : ℕ, (m : K) = a)
  (order : (Fintype.card Γ : K) ≠ 0) (onto : Function.Surjective π)
  (simple : SimplePlane L) (split : SplitInvolution L)
  {t : K} (half : t + t = 1)
  (indep : ∀ a : ι → K, (∃ w, ∀ g, combine a (fun h i => ρ (c.x h i)) g =
      L (π g) w - w) → a = 0)

include trivial sim generate scalars nil ker reduce prime order onto simple split half indep

/-- From independent global classes to all tuple values over the
nilpotent thickening. The scalar actions required here generate the
coefficient ring, as supplied by inertia in the application. -/
theorem lift_joint :
    Function.Surjective (fun u : (π.prod χ).ker => c.x u.val) := by
  let d := c.restrict (π.prod χ).ker.subtype trivial sim
  have move : ∀ r ∈ S, ∀ u, ∃ v, d.x v = r • d.x u := by
    intro r hr
    obtain ⟨g,hg⟩ := scalars r hr
    exact scalar_action π χ c trivial r g hg
  apply d.lift_joint (scalar_stable d S generate move) nil
  let X : G → ι → K × K := fun g i => ρ (c.x g i)
  have cocycle (g h : G) (i : ι) : X (g*h) i = X g i + L (π g) (X h i) := by
    simp only [X, c.x_mul, map_add, reduce]
  have ontoX := joint_values L π χ X cocycle prime order onto simple split half indep
  intro y
  obtain ⟨u,hu⟩ := ontoX (fun i => ρ (y i))
  refine ⟨u, tuple_error _ fun i => ker _ ?_⟩
  rw [Pi.sub_apply, map_sub, sub_eq_zero]
  exact (congrFun hu i).symm

omit sim in
/-- A commutator word preserving an arbitrary further abelian quotient
of the common kernel gives any Hermitian translation, including its
diagonal, simultaneously at every silent element. -/
theorem translate (η : (π.prod χ).ker →* B)
    {e z : W} (unitPair : f.pair e z = 1) {s : R} (halfR : s + s = 1)
    (H : Matrix ι ι R) (hH : Hᴴ = H) :
    ∃ l : List ((π.prod χ).ker × (π.prod χ).ker), l.length = Fintype.card ι ∧
      η (word l) = 1 ∧ ∀ g : G, c.Silent g →
        let g' := (word l).val * g
        (π.prod χ) g' = (π.prod χ) g ∧ c.Silent g' ∧ c.L g' = c.L g ∧
          c.x g' = c.x g ∧ c.value g' = c.value g + H := by
  have sim' (u : (π.prod χ).ker) : c.χ u.val = 1 := by
    have h := c.sim u.val e z
    rw [trivial u, Module.End.one_apply, Module.End.one_apply, unitPair, mul_one] at h
    exact h.symm
  have surj := lift_joint π χ c trivial sim' S generate scalars nil ρ ker L reduce
    prime order onto simple split half indep
  obtain ⟨l,hl,hη,h⟩ := c.value_translate (π.prod χ).ker.subtype trivial sim' η
    surj unitPair halfR H hH
  refine ⟨l,hl,hη,fun g hg => ⟨?_,h g hg⟩⟩
  rw [map_mul, MonoidHom.mem_ker.mp (word l).property, one_mul]

end Lifting
end Selmer.Coprime

#print axioms Selmer.Coprime.average
#print axioms Selmer.Coprime.descend
#print axioms Selmer.Coprime.h1_central
#print axioms Selmer.Coprime.central_kernel
#print axioms Selmer.Coprime.h1_joint
#print axioms Selmer.Coprime.restrict_injective
#print axioms Selmer.Coprime.equivariant_scalar
#print axioms Selmer.Coprime.abelian_kernel
#print axioms Selmer.Coprime.no_fixed
#print axioms Selmer.Coprime.transfer_line
#print axioms Selmer.Coprime.full
#print axioms Selmer.Coprime.no_shear
#print axioms Selmer.Coprime.width_dichotomy
#print axioms Selmer.Coprime.silent_elements
#print axioms Selmer.Coprime.conj_kernel
#print axioms Selmer.Coprime.add_kernel
#print axioms Selmer.Coprime.joint_values
#print axioms Selmer.Coprime.uniform_of_surjective
#print axioms Selmer.Coprime.scalar_stable
#print axioms Selmer.Coprime.tuple_error
#print axioms Selmer.Coprime.scalar_action
#print axioms Selmer.Coprime.lift_joint
#print axioms Selmer.Coprime.translate
