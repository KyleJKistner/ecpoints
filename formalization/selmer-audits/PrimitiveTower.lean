import PrimePowerSwitch
import Selmer.FrameNormTower
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The primitive tuple model at order p^(a+1)

We impose the kernel of the relative trace to order p^a. The full
augmentation kernel would include lower-order factors. The construction
gives the order action and the ordinary-to-cyclotomic division columns.
-/

set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch

open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame
  Selmer.SwitchRing.Frame.Arithmetic Selmer.KummerPreimage Finset

section Identities

variable {S : Type*} [Ring S] (p q : ℕ) (T : S)

def geom (q : ℕ) (T : S) := ∑ i ∈ range q, T ^ i

def rel (p q : ℕ) (T : S) := geom p (T ^ q)

/-- Integral factor of p on the relative trace kernel. -/
def weight (p q : ℕ) (T : S) := -(∑ i ∈ range p, geom (q*i) T)

theorem norm_geom : rel p q T * geom q T = geom (q*p) T := by
  induction p with
  | zero => simp [rel,geom]
  | succ p ih =>
    have e : rel (p+1) q T = rel p q T + (T^q)^p := sum_range_succ _ _
    rw [e,add_mul,ih,← pow_mul,Nat.mul_succ]
    unfold geom
    rw [sum_range_add,mul_sum]
    simp_rw [pow_add]

theorem weight_right : weight p q T * (T-1) = p - rel p q T := by
  rw [weight,neg_mul,sum_mul]
  simp only [geom,geom_sum_mul, sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    pow_mul,rel,neg_sub]

theorem weight_left : (T-1) * weight p q T = p - rel p q T := by
  rw [weight,mul_neg,mul_sum]
  simp only [geom,mul_geom_sum, sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    pow_mul,rel,neg_sub]

theorem weight_embed : weight p q T * (1 - T ^ q) = geom (q*p) T - p * geom q T := by
  have e : 1 - T ^ q = -((T - 1) * geom q T) := by rw [geom,mul_geom_sum,neg_sub]
  rw [e,mul_neg,← mul_assoc,weight_right,sub_mul,norm_geom,neg_sub]

theorem norm_embed (h : T ^ (q*p) = 1) : rel p q T * (1 - T ^ q) = 0 := by
  rw [← neg_sub (T^q),mul_neg,rel,geom,geom_sum_mul,← pow_mul,h,sub_self,neg_zero]

theorem shift_norm (h : T ^ (q*p) = 1) : T^q * rel p q T = rel p q T := by
  have he : (T^q - 1) * rel p q T = 0 := by
    rw [rel,geom,mul_geom_sum,← pow_mul,h,sub_self]
  rw [sub_mul,one_mul] at he
  exact sub_eq_zero.mp he

end Identities

section Order

variable {J k : Type} [CommRing J] [StarRing J] [Field k] [IsDomain J]
  {p a N : ℕ} (C : Cyclo.Data J k N) (hp : Irreducible p)
  (hN : N = p^(a+1)) (primitive : IsPrimitiveRoot C.u N)

include hp hN primitive in
theorem relation : rel p (p^a) C.rootInOrder = 0 := by
  have hpp := (Nat.irreducible_iff_nat_prime p).mp hp
  have h : 0 < N := hN ▸ pow_pos hpp.pos _
  apply C.order.subtype_injective
  simp only [rel,geom,map_sum,map_pow,map_zero,show C.order.subtype C.rootInOrder = C.u from rfl]

  have hn : C.u ^ (p^a) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    have hle := Nat.le_of_dvd (pow_pos hpp.pos a) (primitive.dvd_of_pow_eq_one _ he)
    rw [hN] at hle
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hpp.one_lt (Nat.lt_succ_self a))) hle
  apply mul_right_cancel₀ hn
  rw [geom_sum_mul,← pow_mul,← pow_succ, ← hN, C.root,sub_self,zero_mul]

include hp hN primitive in
theorem order_char_p : (p : C.orderResidue) = 0 := by
  have h := congrArg C.projectOrder (relation C hp hN primitive)
  simpa only [rel,geom,map_sum,map_pow,C.projectOrder_root,one_pow,sum_const,card_range,
    nsmul_eq_mul,mul_one,map_zero] using h

include C hp hN in
omit [IsDomain J] in
theorem integer_char (i : ℤ) (h : (i : k) = 0) : (p : ℤ) ∣ i := by
  have zero : ∀ n : ℕ, (n : k) = 0 → (p : ℤ) ∣ n := fun n hn =>
    Int.natCast_dvd_natCast.mpr ((Cyclo.cast_zero_iff hp (char_p C hN) n).mp hn)
  rcases Int.eq_nat_or_neg i with ⟨n,rfl | rfl⟩
  · exact zero n (by simpa using h)
  · exact dvd_neg.mpr (zero n (by simpa using h))

def powerOrder [Finite k] (size : Nat.card k = p) : LocalOrder C.π C.order where
  σ := C.uniformInOrder
  f := C.order.subtype
  uniform := rfl
  residue := by
    intro x hx
    obtain ⟨i,hi,hρ⟩ := C.order_digit x
    obtain ⟨z,hz⟩ := integer_char C hp hN i (hρ.symm.trans ((C.kernel _).mpr hx))
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change C.projectOrder x = 0
    rw [hi,hz,Int.cast_mul,Int.cast_natCast,order_char_p C hp hN primitive,zero_mul]
  digits := C.digits (digits_surjective C hp hN size)
  regular := C.uniformizer.regular

end Order

section PolynomialOrder

variable {J k : Type} [CommRing J] [StarRing J] [Field k] [IsDomain J]
  {p a N : ℕ} (C : Cyclo.Data J k N) (hp : Irreducible p)
  (hN : N = p^(a+1)) (primitive : IsPrimitiveRoot C.u N)

include hp hN primitive in
theorem integral_char_zero : CharZero J := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra ne
  have h := (prime_dvd_cast C hp hN primitive n n).mp (by rw [hn]; exact dvd_zero _)
  exact (Nat.not_le_of_gt (Nat.lt_pow_self ((Nat.irreducible_iff_nat_prime p).mp hp).one_lt))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h)

open Polynomial
theorem field_divides {F : Type*} [Field F] [CharZero F] {u : F}
    (h : IsPrimitiveRoot u N) (pos : 0 < N) (f : Polynomial ℤ) (hf : aeval u f = 0) :
    cyclotomic N ℤ ∣ f := by
  rw [cyclotomic_eq_minpoly h pos]
  exact minpoly.isIntegrallyClosed_dvd (h.isIntegral pos) hf

include hp hN primitive in
theorem cyclotomic_divides (f : Polynomial ℤ) (hf : aeval C.u f = 0) :
    cyclotomic N ℤ ∣ f := by
  letI := integral_char_zero C hp hN primitive
  have pos : 0 < N := hN ▸ pow_pos (Nat.pos_of_ne_zero hp.ne_zero) _
  let F := FractionRing J
  have h := primitive.map_of_injective (IsFractionRing.injective J F)
  refine field_divides h pos f ?_
  rw [aeval_algebraMap_apply,hf,map_zero]

variable {E : Type*} [AddCommGroup E] (T : AddMonoid.End E)

omit [IsDomain J] in
theorem graph_polynomial (z : J × AddMonoid.End E) (hz : z ∈ graph C T) :
    ∃ f : Polynomial ℤ, aeval C.u f = z.1 ∧ aeval T f = z.2 := by
  change z ∈ Subring.closure {(C.u,T)} at hz
  induction hz using Subring.closure_induction with
  | mem z h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨X,aeval_X _,aeval_X _⟩
  | zero => exact ⟨0,map_zero _,map_zero _⟩
  | one => exact ⟨1,map_one _,map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,hf'⟩ := hx
    obtain ⟨g,hg,hg'⟩ := hy
    exact ⟨f+g, by rw [map_add,hf,hg]; rfl, by rw [map_add,hf',hg']; rfl⟩
  | neg x _ hx =>
    obtain ⟨f,hf,hf'⟩ := hx
    exact ⟨-f, by rw [map_neg,hf]; rfl, by rw [map_neg,hf']; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f,hf,hf'⟩ := hx
    obtain ⟨g,hg,hg'⟩ := hy
    exact ⟨f*g, by rw [map_mul,hf,hg]; rfl, by rw [map_mul,hf',hg']; rfl⟩

variable (traceZero : rel p (p^a) T = 0)

include hp hN primitive traceZero in
theorem graph_zero (v : AddMonoid.End E) (hv : (0,v) ∈ graph C T) : v = 0 := by
  obtain ⟨f,hf,hv⟩ := graph_polynomial C T (0,v) hv
  obtain ⟨g,hg⟩ := cyclotomic_divides C hp hN primitive f hf
  change aeval T f = v at hv
  have h : aeval T (cyclotomic N ℤ) = 0 := by
    rw [hN,cyclotomic_prime_pow_eq_geom_sum ((Nat.irreducible_iff_nat_prime p).mp hp)]
    simp only [map_sum,map_pow,aeval_X]
    exact traceZero
  rw [← hv,hg,map_mul,h,zero_mul]

def orderModule : Module C.order E :=
  Module.compHom _ (graphMap C T (graph_zero C hp hN primitive T traceZero))

theorem order_root (x : E) :
    letI := orderModule C hp hN primitive T traceZero
    C.rootInOrder • x = T x := by
  change graphMap C T (graph_zero C hp hN primitive T traceZero) C.rootInOrder x = _
  rw [graphMap_root]

end PolynomialOrder

section Primitive

variable {E : Type*} [AddCommGroup E] {N : ℕ} [NeZero N] (p q : ℕ)

def shift (N : ℕ) [NeZero N] (E : Type*) [AddCommGroup E] :
    AddMonoid.End (Fin N → E) :=
  AddMonoidHom.mk' (fun x i => x (i+1)) (by intros; rfl)

theorem shift_apply (t : ℕ) (x : Fin N → E) (i : Fin N) :
    ((shift N E ^ t) x) i = x (i + (t : Fin N)) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [pow_succ']
    change ((shift N E ^ t) x) (i+1) = _
    rw [ih,Nat.cast_succ,add_assoc,add_comm (1 : Fin N)]

theorem shift_pow : shift N E ^ N = 1 := by
  apply AddMonoidHom.ext
  intro x
  funext i
  rw [shift_apply,Fin.natCast_self,add_zero]; rfl

theorem end_sum {A : Type*} [AddCommGroup A] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End A) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  let ev : AddMonoid.End A →+ A := AddMonoidHom.mk' (fun t => t x) (fun _ _ => rfl)
  exact map_sum ev f s

theorem rel_apply (x : Fin N → E) (i : Fin N) :
    rel p q (shift N E) x i = ∑ j : Fin p, x (i + ((q*j.val : ℕ) : Fin N)) := by
  unfold rel geom
  rw [end_sum,Finset.sum_apply, Finset.sum_range]
  simp only [← pow_mul,shift_apply]

def primitiveTuples (p q N : ℕ) [NeZero N] (E : Type*) [AddCommGroup E] :
    AddSubgroup (Fin N → E) := (rel p q (shift N E)).ker

abbrev Core (p q N : ℕ) [NeZero N] (E : Type*) [AddCommGroup E] :=
  ↥(primitiveTuples p q N E)

def spin (p q N : ℕ) [NeZero N] (E : Type*) [AddCommGroup E] :
    AddMonoid.End (Core p q N E) where
  toFun x := ⟨shift N E x.val,by
    change rel p q (shift N E) (shift N E x.val) = 0
    have hx : rel p q (shift N E) x.val = 0 := x.property
    have e : Commute (rel p q (shift N E)) (shift N E) := by
      unfold rel geom
      exact Commute.sum_left _ _ _ (fun i _ =>
        ((Commute.refl (shift N E)).pow_left q).pow_left i)
    change (rel p q (shift N E) * shift N E) x.val = 0
    rw [e.eq]
    change shift N E (rel p q (shift N E) x.val) = 0
    rw [hx,map_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem spin_power (t : ℕ) (x : Core p q N E) :
    ((spin p q N E ^ t) x).val = (shift N E ^ t) x.val := by
  induction t with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ t ih =>
    rw [pow_succ',pow_succ']
    change shift N E (((spin p q N E ^ t) x).val) = shift N E ((shift N E ^ t) x.val)
    rw [ih]

theorem spin_rel : rel p q (spin p q N E) = 0 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  let i := (primitiveTuples p q N E).subtype
  change i (rel p q (spin p q N E) x) = 0
  have hx : rel p q (shift N E) x.val = 0 := x.property
  rw [← hx]
  unfold rel geom
  simp only [end_sum,map_sum,← pow_mul]
  exact sum_congr rfl fun j _ => spin_power p q (q*j) x

end Primitive

section Projection
variable {N p q : ℕ} [NeZero N] [NeZero p] [NeZero q] {E : Type*} [AddCommGroup E]
    (hN : N = q*p)

def block (p q : ℕ) [NeZero p] (i : Fin N) : Fin p := (i.val / q : ℕ)

include hN in
theorem block_add (i : Fin N) (j : Fin p) :
    block p q (i + ((q*j.val : ℕ) : Fin N)) = block p q i + j := by
  apply Fin.ext
  simp only [block, Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  have h (m : ℕ) : m % N / q = m / q % p := by rw [hN,Nat.mod_mul_right_div_self]
  rw [h,Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.mod_mod,Nat.mod_add_mod]

def slice (p q : ℕ) [NeZero p] : AddMonoid.End (Fin N → E) where
  toFun x i := if block p q i = 0 then x i else 0
  map_zero' := by funext i; split <;> rfl
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp

include hN in
omit [NeZero p] [NeZero q] in
theorem shift_cycle : shift N E ^ (q*p) = 1 := by rw [← hN]; exact shift_pow

include hN in
theorem projection (y : Fin N → E) (hy : (shift N E ^ q) y = y) :
    rel p q (shift N E) (slice p q y) = y := by
  have h (j : ℕ) : (shift N E ^ (q*j)) y = y := by
    rw [pow_mul]
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ']
      change (shift N E ^ q) (((shift N E ^ q)^j) y) = y
      rw [ih,hy]
  funext i
  rw [rel_apply,Finset.sum_eq_single_of_mem (-(block p q i)) (Finset.mem_univ _)]
  · change (if block p q (i + ((q * (-(block p q i)).val : ℕ) : Fin N)) = 0 then _ else _) = _
    rw [block_add hN,add_neg_cancel,if_pos rfl,← shift_apply _ y i,h]
  · intro j _ ne
    have e : block p q i + j ≠ 0 := fun hz => ne (eq_neg_of_add_eq_zero_right hz)
    exact if_neg (by rw [block_add hN]; exact e)

include hN in
theorem divisible (div : ∀ x : E, ∃ y, p • y = x) (x : Core p q N E) :
    ∃ y : Core p q N E, p • y = x := by
  choose y hy using fun i => div (x.val i)
  have h : p • y = x.val := funext hy
  let d := rel p q (shift N E)
  have fix : (shift N E ^ q) (d y) = d y :=
    DFunLike.congr_fun (shift_norm p q (shift N E) (shift_cycle hN)) y
  have mem : d (y - slice p q (d y)) = 0 := by
    rw [map_sub,projection hN _ fix,sub_self]
  refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
  have hx : d x.val = 0 := x.property
  change p • (y - slice p q (d y)) = x.val
  rw [smul_sub,← map_nsmul, ← map_nsmul,h,hx,map_zero,sub_zero]

end Projection

section Columns

variable {N p q : ℕ} [NeZero N] {E : Type*} [AddCommGroup E]
    (hN : N = q*p)

def spike : E →+ (Fin N → E) where
  toFun x i := if i = 0 then x else 0
  map_zero' := by funext i; split <;> rfl
  map_add' x y := by funext i; simp only [Pi.add_apply]; split <;> simp

def embed : E →+ Core p q N E where
  toFun x := ⟨(1 - shift N E ^ q) (spike x),
    DFunLike.congr_fun (norm_embed p q (shift N E) (shift_cycle hN)) (spike x)⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

theorem sum_spike (x : E) (i : Fin N) :
    geom N (shift N E) (spike x) i = x := by
  rw [geom,end_sum,Finset.sum_apply,Finset.sum_range]
  simp only [shift_apply,Fin.cast_val_eq_self]
  exact (Equiv.sum_comp (Equiv.addLeft i) (spike x)).trans (by simp [spike])

theorem end_neg {A : Type*} [AddCommGroup A] (f : AddMonoid.End A) (t : A) :
    (-f) t = -f t := rfl

theorem spin_weight (x : Core p q N E) :
    (weight p q (spin p q N E) x).val = weight p q (shift N E) x.val := by
  let i := (primitiveTuples p q N E).subtype
  change i (weight p q (spin p q N E) x) = _
  unfold weight geom
  rw [end_neg, end_neg, map_neg,end_sum,map_sum,end_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [end_sum,map_sum,end_sum]
  exact sum_congr rfl fun j _ => spin_power p q j x

theorem weight_formula (x : E) (i : Fin N) :
    (weight p q (spin p q N E) (embed hN x)).val i =
      x - p • ((geom q (shift N E) (spike x)) i) := by
  rw [spin_weight]
  change ((weight p q (shift N E) * (1-shift N E^q)) (spike x)) i = _
  rw [weight_embed,← hN]
  change geom N (shift N E) (spike x) i - ((p : AddMonoid.End (Fin N → E))
      (geom q (shift N E) (spike x))) i = _
  rw [sum_spike,AddMonoid.End.natCast_apply,Pi.smul_apply]

theorem first_column (x : E) (hx : p • x = 0) (i : Fin N) :
    (weight p q (spin p q N E) (embed hN x)).val i = x := by
  rw [weight_formula,← Pi.smul_apply,← map_nsmul,← map_nsmul,hx,map_zero,map_zero,Pi.zero_apply,sub_zero]

theorem step (x : Core p q N E) :
    (spin p q N E - 1) (weight p q (spin p q N E) x) = p • x := by
  change ((spin p q N E - 1) * weight p q (spin p q N E)) x = _
  rw [weight_left,spin_rel,sub_zero,AddMonoid.End.natCast_apply]

def column (x : ℕ → E) (n : ℕ) : Core p q N E :=
  (weight p q (spin p q N E) ^ n) (embed hN (x n))

theorem column_step (x : ℕ → E) (hx : ∀ n, p • x (n+1) = x n) (n : ℕ) :
    (spin p q N E - 1) (column hN x (n+1)) = column hN x n := by
  let T := spin p q N E
  let w := weight p q T
  rw [column,column,pow_succ']
  change (T - 1) (w ((w^n) (embed hN (x (n+1))))) = (w^n) (embed hN (x n))
  rw [step,← map_nsmul,← map_nsmul,hx]

theorem column_first (x : ℕ → E) (hx : p • x 1 = 0) (i : Fin N) :
    (column hN x 1).val i = x 1 := by
  rw [column,pow_one,first_column hN _ hx]

end Columns

section Kernel

variable {p q N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E]

theorem fixed_iff (x : Core p q N E) :
    spin p q N E x = x ↔ ∀ i, x.val i = x.val 0 := by
  constructor
  · intro h i
    have e (t : ℕ) : (spin p q N E ^ t) x = x := by
      induction t with
      | zero => rw [pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ']
        change spin p q N E ((spin p q N E ^ n) x) = x
        rw [ih,h]
    have he := congrFun ((spin_power p q i.val x).symm.trans (congrArg Subtype.val (e i.val))) 0
    simpa only [shift_apply,zero_add,Fin.cast_val_eq_self] using he
  · intro h
    apply Subtype.ext
    funext i
    exact (h (i+1)).trans (h i).symm

def diagonal : (p : AddMonoid.End E).ker ≃+ (spin p q N E - 1).ker where
  toFun x := ⟨⟨fun _ => x.val,by
    change rel p q (shift N E) (fun _ => x.val) = 0
    funext i
    rw [rel_apply,Finset.sum_const,card_univ,Fintype.card_fin]
    exact (AddMonoidHom.mem_ker.mp x.property)⟩,by
      change spin p q N E _ - _ = 0
      apply sub_eq_zero.mpr
      rfl⟩
  invFun x := ⟨x.val.val 0,by
    rw [AddMonoidHom.mem_ker, AddMonoid.End.natCast_apply]
    have h := (fixed_iff x.val).mp (sub_eq_zero.mp x.property)
    have h' := congrFun (show rel p q (shift N E) x.val.val = 0 from x.val.property) 0
    rw [rel_apply] at h'
    simp only [h,Finset.sum_const,card_univ,Fintype.card_fin] at h'
    exact h'⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (funext fun i =>
    ((fixed_iff x.val).mp (sub_eq_zero.mp x.property) i).symm))
  map_add' _ _ := rfl

variable {Γ : Type*} [Group Γ] (H : Γ →* AddMonoid.End E)

def onCore (p q N : ℕ) [NeZero N] (g : Γ) : AddMonoid.End (Core p q N E) where
  toFun x := ⟨fun i => H g (x.val i),by
    change rel p q (shift N E) (fun i => H g (x.val i)) = 0
    funext i
    have h : rel p q (shift N E) x.val = 0 := x.property
    rw [rel_apply, ← map_sum, ← rel_apply,h,Pi.zero_apply,map_zero]⟩
  map_zero' := Subtype.ext (funext (fun _ => map_zero _))
  map_add' _ _ := Subtype.ext (funext (fun _ => map_add _ _ _))

def plainAction (p q N : ℕ) [NeZero N] : Γ →* AddMonoid.End (Core p q N E) where
  toFun := onCore H p q N
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change H 1 (x.val i) = _
    rw [map_one]; rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change H (g*h) (x.val i) = _
    rw [map_mul]; rfl

theorem plain_embed (hN : N = q*p) (g : Γ) (x : E) :
    plainAction H p q N g (embed hN x) = embed hN (H g x) := by
  apply Subtype.ext
  funext i
  change H g (spike x i - ((shift N E ^ q) (spike x)) i) =
    spike (H g x) i - ((shift N E ^ q) (spike (H g x))) i
  rw [shift_apply, shift_apply,map_sub]
  simp [spike,apply_ite (H g)]

open Filter Primitive

theorem plain_orbit {F : Γ → Filter Γ} (orb : ∀ x, LC₁ F (fun g => H g x))
    (x : Core p q N E) : LC₁ F (fun g => plainAction H p q N g x) := by
  intro g
  have aux (s : Finset (Fin N)) :
      ∀ᶠ h in F g, ∀ i ∈ s, H h (x.val i) = H g (x.val i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      exact ((orb (x.val i) g).and ih).mono fun _ e => by simpa using e
  exact (aux Finset.univ).mono fun _ e => Subtype.ext (funext fun i => e i (Finset.mem_univ _))

end Kernel

end ECPoints.PrimePowerSwitch
