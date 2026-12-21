import Selmer.GeoFree
import Selmer.CycloDigits
import Selmer.Duality
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Simultaneous congruences at arbitrarily large precisions

A single ultrafilter extending the tails of ℕ selects compatible residues
of each sequence. Finiteness of the residue field and completeness suffice.
The same filter works on any finite free module and its quotients.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ECPoints.Global.Adic
open Function Filter Module Selmer Selmer.KummerPreimage Selmer.Duality
open scoped Classical

variable {J : Type} [CommRing J] {M N : Type*} [AddCommGroup M] [Module J M]
  [AddCommGroup N] [Module J N] (π : J) {I : Type} [Fintype I]

local notation "U" => (hyperfilter ℕ : Filter ℕ)

/-- Reduction of a module modulo a power of a scalar. -/
abbrev reduce (M : Type*) [AddCommGroup M] [Module J M] (k : ℕ) :
    M →ₗ[J] ModScalar M (π^k) :=
  (LinearMap.range (LinearMap.lsmul J M (π^k))).mkQ

theorem reduce_eq (x y : M) (k : ℕ) :
    reduce π M k x = reduce π M k y ↔ ∃ z, x - y = π^k • z := by
  rw [reduce,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  exact exists_congr fun _ => eq_comm

theorem reduce_zero (x : M) (k : ℕ) :
    reduce π M k x = 0 ↔ ∃ z, x = π^k • z := by
  simpa only [map_zero,sub_zero] using reduce_eq π x 0 k

theorem reduce_mono {k m : ℕ} (le : k ≤ m) {x y : M}
    (h : reduce π M m x = reduce π M m y) : reduce π M k x = reduce π M k y := by
  obtain ⟨z,hz⟩ := (reduce_eq π x y m).mp h
  obtain ⟨a,ha⟩ := pow_dvd_pow π le
  exact (reduce_eq π x y k).mpr ⟨a • z,by rw [hz,ha,mul_smul]⟩

theorem reduce_map (f : M →ₗ[J] N) {k : ℕ} {x y : M}
    (h : reduce π M k x = reduce π M k y) :
    reduce π N k (f x) = reduce π N k (f y) := by
  obtain ⟨z,hz⟩ := (reduce_eq π x y k).mp h
  exact (reduce_eq π _ _ k).mpr ⟨f z,by rw [← map_sub,hz,map_smul]⟩

def Separates (M : Type*) [AddCommGroup M] [Module J M] : Prop :=
  ∀ x : M, (∀ k, reduce π M k x = 0) → x = 0

def HasLimits (M : Type*) [AddCommGroup M] [Module J M] : Prop :=
  ∀ f : ℕ → M, ∃ x : M, ∀ k : ℕ, ∀ᶠ n in U, reduce π M k (f n) = reduce π M k x

variable {π}

theorem Separates.eq (s : Separates π M) (x y : M)
    (h : ∀ k, reduce π M k x = reduce π M k y) : x = y :=
  sub_eq_zero.mp (s _ fun k => by rw [map_sub,h k,sub_self])

omit [Fintype I] in
theorem Separates.gen (s : Separates π M) (c : Complete π) (f : (I → J) →ₗ[J] M)
    (h : Surjective ((reduce π M 1).comp f)) : Surjective f := by
  apply generate c (fun x hx => s x fun k => (reduce_zero π x k).mpr (hx k)) f
  intro x
  obtain ⟨v,hv⟩ := h (reduce π M 1 x)
  exact ⟨v,by simpa only [pow_one] using (reduce_eq π x (f v) 1).mp hv.symm⟩

theorem HasLimits.quotient (lim : HasLimits π M) (f : M →ₗ[J] N) (sur : Surjective f) :
    HasLimits π N := by
  intro g
  choose a ha using fun n => sur (g n)
  obtain ⟨x,hx⟩ := lim a
  refine ⟨f x,fun k => ?_⟩
  filter_upwards [hx k] with n h
  rw [← ha n]
  exact reduce_map π f h

theorem HasLimits.pi (lim : HasLimits π M) : HasLimits π (I → M) := by
  intro g
  choose x hx using fun i => lim (fun n => g n i)
  refine ⟨x,fun k => ?_⟩
  filter_upwards [eventually_all.mpr fun i => hx i k] with n h
  choose a ha using fun i => (reduce_eq π _ _ k).mp (h i)
  exact (reduce_eq π _ _ k).mpr ⟨a,funext ha⟩

theorem HasLimits.closed (lim : HasLimits π M) (sep : Separates π N)
    (f : M →ₗ[J] N) (y : N)
    (h : ∀ k, ∃ x, reduce π N k y = reduce π N k (f x)) : y ∈ LinearMap.range f := by
  choose g hg using h
  obtain ⟨x,hx⟩ := lim g
  refine ⟨x,sep.eq _ _ fun k => ?_⟩
  obtain ⟨n,he,hne⟩ := ((hx k).and ((eventually_ge_atTop k).filter_mono
    Nat.hyperfilter_le_atTop)).exists
  exact (reduce_map π f he).symm.trans (reduce_mono π hne (hg n)).symm

variable [StarRing J] {κ : Type} [Field κ] {p : ℕ} (C : Cyclo.Data J κ p)

theorem separated : Separates C.π J := by
  intro x hx
  exact C.uniformizer.separated C.ρ C.pi_zero x fun k => (reduce_zero _ _ _).mp (hx k)

omit [Fintype I] [StarRing J] in
theorem separates_pi (s : Separates π M) : Separates π (I → M) := by
  intro x hx
  funext i
  apply s
  intro k
  obtain ⟨y,h⟩ := (reduce_zero _ _ _).mp (hx k)
  exact (reduce_zero _ _ _).mpr ⟨y i,congrFun h i⟩

theorem scalar_eq (x y : J) (m : ℕ) :
    reduce C.π J m x = reduce C.π J m y ↔ C.fJ m x = C.fJ m y := by
  rw [reduce_eq,C.eq]
  rfl

theorem limits [Finite κ] (c : Complete C.π) : HasLimits C.π J := by
  intro f
  have h (k : ℕ) : ∃ x : J, ∀ᶠ n in U, reduce C.π J k (f n) = reduce C.π J k x := by
    have a : ∀ᶠ n in U, ∃ b : C.R k, C.fJ k (f n) = b :=
      Eventually.of_forall fun _ => ⟨_,rfl⟩
    obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp a
    obtain ⟨x,rfl⟩ := C.onto k b
    exact ⟨x,hb.mono fun _ e => (scalar_eq C _ _ k).mpr e⟩
  choose g hg using h
  have step (k : ℕ) : ∃ z, g (k+1) - g k = C.π ^ k * z := by
    obtain ⟨_,hu,hv⟩ := ((hg (k+1)).and (hg k)).exists
    exact (reduce_eq _ _ _ _).mp ((reduce_mono C.π (Nat.le_succ k) hu).symm.trans hv)
  obtain ⟨x,hx⟩ := c g step
  exact ⟨x,fun k => (hg k).mono fun _ h' => h'.trans ((reduce_eq _ _ _ _).mpr (hx k)).symm⟩

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.limits
#print axioms ECPoints.Global.Adic.HasLimits.closed
