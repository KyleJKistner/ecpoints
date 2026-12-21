import Selmer.ExcisionTrace

/-!
# Vanishing of the extra unramified local H²

For the unramified local quotient, Frobenius generates a copy of
the natural numbers dense in the profinite integers. Its residue
coordinates modulo every positive integer form a neighbourhood basis.

We construct a continuous primitive of an arbitrary scalar two-cocycle
by summing against Frobenius. A partial sum of a periodic sequence of
period m in characteristic p has period p*m. The residue coordinate
modulo p*m therefore supplies a continuous primitive on the full group.
The action on the scalar need not be trivial.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace
open Filter Primitive Boundary ScalarRealization

variable {D k : Type*} [Group D] [Field k] {N : D → Filter D}

/-- The compactness and residue data of the unramified quotient.
Residues are represented by natural numbers in [0,n). -/
structure Procyclic (N : D → Filter D) where
  fr : D
  residue : ℕ → D → ℕ
  bounded : ∀ n, 0 < n → ∀ g, residue n g < n
  lc : ∀ n, 0 < n → LC₁ N (residue n)
  power : ∀ n, 0 < n → ∀ i : ℕ, residue n (fr ^ i) = i % n
  basis : ∀ g, ∀ U ∈ N g, ∃ n : ℕ, 0 < n ∧ ∀ x, residue n x = residue n g → x ∈ U
  compact : ∀ U : D → Set D, (∀ g, U g ∈ N g) →
    ∃ F : Finset D, ∀ x, ∃ g ∈ F, x ∈ U g

namespace Procyclic
variable (P : Procyclic N)

include P in
theorem center (g : D) {U : Set D} (h : U ∈ N g) : g ∈ U := by
  obtain ⟨_,_,e⟩ := P.basis g U h
  exact e g rfl

theorem dense (g : D) {U : Set D} (h : U ∈ N g) : ∃ i : ℕ, P.fr ^ i ∈ U := by
  obtain ⟨n,hn,e⟩ := P.basis g U h
  exact ⟨P.residue n g,e _ ((P.power n hn _).trans (Nat.mod_eq_of_lt (P.bounded n hn g)))⟩

/-- Compactness makes the local periods uniform. -/
theorem periodic {Y : Type*} (f : D → Y) (hf : LC₁ N f) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : ℕ, f (P.fr ^ (i+m)) = f (P.fr ^ i) := by
  choose n hn e using fun g => P.basis g _ (hf g)
  let U (g : D) := {x | P.residue (n g) x = P.residue (n g) g}
  obtain ⟨F,hF⟩ := P.compact U (fun g => P.lc (n g) (hn g) g)
  let m := ∏ g ∈ F, n g
  refine ⟨m,Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun g _ =>
    (hn g).ne'),fun i => ?_⟩
  obtain ⟨g,hg,eg⟩ := hF (P.fr ^ i)
  have he : P.residue (n g) (P.fr ^ (i+m)) = P.residue (n g) (P.fr ^ i) := by
    rw [P.power _ (hn g),P.power _ (hn g)]
    obtain ⟨l,hl⟩ : n g ∣ m := Finset.dvd_prod_of_mem n hg
    rw [hl,Nat.add_mul_mod_self_left]
  exact (show f (P.fr ^ (i+m)) = f g from e g _ (he.trans eg)).trans
    (show f (P.fr ^ i) = f g from e g _ eg).symm

private def partialSum (f : D → k) : ℕ → k
  | 0 => 0
  | i + 1 => partialSum f i + f (P.fr ^ i)

private theorem step (f : D → k) (m : ℕ)
    (period : ∀ i : ℕ, f (P.fr ^ (i+m)) = f (P.fr ^ i)) (n : ℕ) :
    P.partialSum f (n+m) = P.partialSum f n + P.partialSum f m := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Nat.succ_add,partialSum,period,ih,partialSum]
    abel

private theorem partial_mod (f : D → k) (m : ℕ)
    (period : ∀ i : ℕ, f (P.fr ^ (i+m)) = f (P.fr ^ i))
    (p : ℕ) (hp : (p : k) = 0) (n : ℕ) :
    P.partialSum f (n % (m*p)) = P.partialSum f n := by
  have h (a b : ℕ) : P.partialSum f (a + m*b) =
      P.partialSum f a + (b : k) * P.partialSum f m := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,P.step f m period,ih,Nat.cast_succ,add_mul,
        one_mul,add_assoc]
  have e := h (n % (m*p)) (p * (n / (m*p)))
  rw [← Nat.mul_assoc,Nat.mod_add_div,Nat.cast_mul,hp,zero_mul,zero_mul,add_zero] at e
  exact e.symm

/-- The primitive is forced by the values at the generator and our
choice b(fr) = 0. No normalization of the input cocycle is needed. -/
theorem along_generator (χ : D →* k) (f : D → k) (hf : LC₁ N f)
    (p : ℕ) (pos : 0 < p) (hp : (p : k) = 0) :
    ∃ b : D → k, LC₁ N b ∧ ∀ i : ℕ, d₁ χ b (P.fr ^ i) P.fr = f (P.fr ^ i) := by
  obtain ⟨m,hm,period⟩ := P.periodic f hf
  let b (x : D) := f 1 - P.partialSum f (P.residue (m*p) x)
  have hb (i : ℕ) : b (P.fr ^ i) = f 1 - P.partialSum f i := by
    dsimp only [b]
    rw [P.power _ (Nat.mul_pos hm pos),P.partial_mod f m period p hp]
  have hfr : b P.fr = 0 := by
    simpa [partialSum] using hb 1
  refine ⟨b,fun x => (P.lc _ (Nat.mul_pos hm pos) x).mono fun y e =>
    congrArg (fun i => f 1 - P.partialSum f i) e,?_⟩
  intro i
  rw [d₁,hfr,mul_zero,← pow_succ,hb,hb,partialSum]
  abel

private theorem determine (χ : D →* k) {a : D → D → k} (ha : a ∈ cycles χ N)
    (edge : ∀ i : ℕ, a (P.fr ^ i) P.fr = 0) : a = 0 := by
  obtain ⟨lc,hc⟩ := mem_cycles.mp ha
  have ef (g : D) : a g P.fr = 0 := by
    obtain ⟨U,hU,V,hV,e⟩ := lc g P.fr
    obtain ⟨i,hi⟩ := P.dense g hU
    exact (e _ hi P.fr (P.center _ hV)).symm.trans (edge i)
  have shift (g h : D) : a g (h*P.fr) = a g h := by
    have e := congrFun (congrFun (congrFun hc g) h) P.fr
    simpa only [d₂,ef,mul_zero,sub_zero,zero_add,Pi.zero_apply,sub_eq_zero] using e
  have powers (g : D) (n : ℕ) : a g (P.fr ^ n) = 0 := by
    induction n with
    | zero => simpa only [pow_zero,one_mul,ef,eq_comm] using shift g 1
    | succ i ih => rw [pow_succ,shift,ih]
  funext g h
  obtain ⟨U,hU,V,hV,e⟩ := lc g h
  obtain ⟨i,hi⟩ := P.dense h hV
  exact (e g (P.center _ hU) _ hi).symm.trans (powers g i)

variable {χ : D →* k} (L : Conditions χ N)

include P L in
theorem exact (p : ℕ) (pos : 0 < p) (hp : (p : k) = 0)
    {a : D → D → k} (ha : a ∈ cycles χ N) :
    ∃ b, LC₁ N b ∧ d₁ χ b = a := by
  have hf : LC₁ N (fun g => a g P.fr) := by
    intro g
    obtain ⟨U,hU,V,hV,e⟩ := (mem_cycles.mp ha).1 g P.fr
    exact mem_of_superset hU fun x hx => e x hx _ (P.center _ hV)
  obtain ⟨b,hb,eb⟩ := P.along_generator χ _ hf p pos hp
  refine ⟨b,hb,sub_eq_zero.mp (P.determine χ
    ((cycles χ N).sub_mem (L.cob_mem b hb) ha) ?_)⟩
  intro i
  exact sub_eq_zero.mpr (eb i)

include P in
theorem trivial (p : ℕ) (pos : 0 < p) (hp : (p : k) = 0) : Subsingleton L.H2 := by
  have zero (a : L.H2) : a = 0 := by
    obtain ⟨z,rfl⟩ := L.cls_surjective a
    exact (L.cls_zero z).mpr (P.exact L p pos hp z.property)
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

include P in
theorem finite [Finite k] : Subsingleton L.H2 := by
  letI := Fintype.ofFinite k
  apply P.trivial L (Fintype.card k) Fintype.card_pos
  have e := Fintype.sum_equiv (Equiv.addRight (1 : k)) (fun x => x + 1) (fun x => x)
    (fun _ => rfl)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

end Procyclic

namespace Arrow
variable {Γ G J S T U : Type*} [Group Γ] [Group G] [Group J]
    {A : Sites Γ S} {B : Sites G T} {W : Sites J U}
    (s : Arrow A B) (t : Arrow A W)
    {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {M : G → Filter G} {P : ∀ v, B.D v → Filter (B.D v)}
    {V : J → Filter J} {Q : ∀ v, W.D v → Filter (W.D v)}
    (hs : s.Continuous N O M P) (ht : t.Continuous N O V Q)
    {χ : Γ →* k} [Finite k] [Fintype T] [Fintype U]
    (E : Data B (χ.comp s.φ) M P) (F : Data W (χ.comp t.φ) V Q)

/-- The additional local groups can be supplied directly as unramified
procyclic groups. No assumption on their cohomology remains. -/
theorem compare_procyclic (L : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
    (i : T ↪ U)
    (old : ∀ v (a : ∀ p, (L p).H2),
      s.contribution hs E v (L (s.j v)) (a (s.j v)) =
        t.contribution ht F (i v) (L (t.j (i v))) (a (t.j (i v))))
    (extra : ∀ u ∉ Set.range i, Procyclic (O (t.j u))) :
    s.EqualSum (O := O) t E F :=
  s.omit_inflate hs t ht E F L i old fun u hu => (extra u hu).finite (L (t.j u))

end Arrow

#print axioms Procyclic.along_generator
#print axioms Procyclic.exact
#print axioms Procyclic.finite
#print axioms Arrow.compare_procyclic

end Selmer.ExcisionTrace
