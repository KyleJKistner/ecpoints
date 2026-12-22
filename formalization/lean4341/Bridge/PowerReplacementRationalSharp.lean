import Bridge.PowerReplacementRationalLevel

/-!
# Exactly which event values are determined by cyclic fixed-field data?

At an unramified prime the one-prime data of every cyclic fixed field
detect precisely the rational conjugacy class. A raw oriented label
can fail this test, even for a cyclic group of order three.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open Subgroup

variable {G : Type*} [Group G]

def SameData (x y : G) : Prop :=
  ∀ H : Subgroup G, IsCyclic H →
    conjugators (· ∈ H) x = conjugators (· ∈ H) y

theorem SameData.symm {x y : G} (h : SameData x y) : SameData y x :=
  fun H hc => (h H hc).symm

theorem SameData.conj (x g : G) : SameData (g⁻¹ * x * g) x :=
  fun _ _ => conjugators_conj _ x g

theorem SameData.powers {x y : G} (he : zpowers x = zpowers y) : SameData x y :=
  fun H _ => conjugators_generators _ (Generators.subgroup H) x y he

variable [Finite G] {x y : G}

theorem SameData.inside (h : SameData x y) : ∃ g, g⁻¹ * y * g ∈ zpowers x := by
  have hp : 0 < conjugators (· ∈ zpowers x) y := by
    rw [← h _ inferInstance]
    have : Nonempty {a : G // a⁻¹ * x * a ∈ zpowers x} :=
      ⟨⟨1,by simp [mem_zpowers]⟩⟩
    exact Nat.card_pos
  obtain ⟨⟨g,hg⟩⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨g,hg⟩

omit [Finite G] in
theorem conj_order (x g : G) : orderOf (g⁻¹ * x * g) = orderOf x := by
  simpa only [MulAut.conj_apply,inv_inv] using (MulAut.conj g⁻¹).orderOf_eq x

theorem SameData.conj_powers (h : SameData x y) :
    ∃ g, zpowers (g⁻¹ * y * g) = zpowers x := by
  obtain ⟨g,hg⟩ := h.inside
  obtain ⟨a,ha⟩ := h.symm.inside
  refine ⟨g,Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hg) ?_⟩
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_zpowers,
    Fintype.card_zpowers,conj_order]
  have hl := orderOf_dvd_of_mem_zpowers ha
  rw [conj_order] at hl
  exact Nat.le_of_dvd (orderOf_pos _) hl

theorem data_iff (P : G → Prop) :
    (∀ x y, SameData x y → (P x ↔ P y)) ↔ Stable P ∧ Generators P := by
  refine ⟨fun h => ⟨fun x g => h _ _ (SameData.conj x g),
    fun _ _ e => h _ _ (SameData.powers e)⟩,?_⟩
  rintro ⟨hs,hg⟩ x y h
  obtain ⟨g,e⟩ := h.conj_powers
  exact (hg x _ e.symm).trans (hs y g)

/-- On a generator-stable domain, all simultaneous readings may
transform by the same prime-to-p power. The target set must be stable
under that joint change of orientation. -/
theorem scaled_readings (p : Nat.Primes) {W : Type*}
    (domain : G → Prop) (hd : Generators domain)
    (read : G → W) (scale : ℕ → W → W) (test : W → Prop)
    (change : ∀ g, domain g → ∀ n : ℕ, ¬ p.val ∣ n → domain (g^n) →
      read (g^n) = scale n (read g))
    (invariant : ∀ n, ¬ p.val ∣ n → ∀ w, test w → test (scale n w)) :
    Generators (fun g => domain g ∧ test (read g)) := by
  suffices mono : ∀ a b, zpowers a = zpowers b → domain a ∧ test (read a) →
      domain b ∧ test (read b) from fun a b e => ⟨mono a b e,mono b a e.symm⟩
  rintro a b he ⟨ha,h⟩
  have hb := (hd a b he).mp ha
  obtain ⟨n,hn,rfl⟩ := prime_power_lift p he
  exact ⟨hb,by rw [change a ha n hn hb]; exact invariant n hn _ h⟩

/-- A single orientation is shared by every coordinate of the vector.
The coordinates may take values in distinct groups. -/
theorem joint_orientation (p : Nat.Primes) {ι : Type*} {A : ι → Type*}
    [∀ i, Group (A i)] (f : ∀ i, G →* A i) (a : ∀ i, A i) :
    Generators (fun g => ∃ n : ℕ, ¬ p.val ∣ n ∧ ∀ i, f i g = a i ^ n) := by
  let test (g : G) := ∃ n : ℕ, ¬ p.val ∣ n ∧ ∀ i, f i g = a i ^ n
  suffices mono : ∀ x y, zpowers x = zpowers y → test x → test y from
    fun x y e => ⟨mono x y e,mono y x e.symm⟩
  rintro x y he ⟨m,hm,h⟩
  obtain ⟨n,hn,rfl⟩ := prime_power_lift p he
  exact ⟨m*n,fun hd => (p.property.dvd_mul.mp hd).elim hm hn,
    fun i => by rw [map_pow,h i,pow_mul]⟩

omit [Finite G] in
theorem raw_label {A : Type*} [CommGroup A] (f : G →* A) (a : A)
    (hit : a ∈ f.range) (ne : a⁻¹ ≠ a) :
    Stable (fun x => f x = a) ∧ ¬ Generators (fun x => f x = a) := by
  constructor
  · intro x g
    simp only [map_mul,map_inv,mul_comm (f g)⁻¹,mul_assoc,mul_inv_cancel,mul_one]
  · obtain ⟨x,rfl⟩ := hit
    intro h
    have he := (h x⁻¹ x zpowers_inv).mpr rfl
    exact ne ((map_inv f x).symm.trans he)

theorem label_three :
    Stable (fun x : Multiplicative (ZMod 3) => x.toAdd = 1) ∧
    ¬ Generators (fun x : Multiplicative (ZMod 3) => x.toAdd = 1) :=
  raw_label (MonoidHom.id (Multiplicative (ZMod 3))) (Multiplicative.ofAdd 1)
    ⟨_,rfl⟩ (by change (-1 : ZMod 3) ≠ 1; decide)

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.SameData.conj_powers
#print axioms ECPoints.Exclusion.PrimeIdeals.data_iff
#print axioms ECPoints.Exclusion.PrimeIdeals.scaled_readings
#print axioms ECPoints.Exclusion.PrimeIdeals.joint_orientation
#print axioms ECPoints.Exclusion.PrimeIdeals.raw_label
#print axioms ECPoints.Exclusion.PrimeIdeals.label_three
