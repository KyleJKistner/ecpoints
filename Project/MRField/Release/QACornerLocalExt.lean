import MRField.Release.QACornerDescent
import MRField.Discrete
import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-! # Determination of a crossed cochain by inertia and one Frobenius

Use density for the pair of locally constant functions. The coefficient
action on Frobenius need not be trivial.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace QACorner
open MRField MRField.Arch OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
  (i : qbar →+* Qpbar ℓ) {M : Type} [AddCommGroup M]
  {ρ : DiscreteAction (SAV.GK K) M}
local notation "J" => number K
local notation "τ" => localMap (k := K) i
local notation "H" => localGal J i

theorem local_ext {x y : SAV.GK K → M} (hx : ρ.crossed x) (hy : ρ.crossed y)
    (inert : ∀ v : H, v.val ∈ inertia ℓ → x (τ v) = y (τ v))
    (g : H) (hg : IsGeoFrob g.val (resCard J i)) (at_g : x (τ g) = y (τ g)) :
    ∀ v, x (τ v) = y (τ v) := by
  have pow (n : ℕ) : x (τ (g^n)) = y (τ (g^n)) := by
    induction n with
    | zero => rw [pow_zero]; exact inert _ (inertia ℓ).one_mem
    | succ n ih => rw [pow_succ,map_mul,hx.2,hy.2,ih,at_g]
  have cont : Continuous τ := (continuous_back K).comp (continuous_resK J i)
  let tag (v : H) := (x (τ v),y (τ v))
  have lc : IsLocallyConstant tag := (hx.1.prodMk hy.1).comp_continuous cont
  intro v
  obtain ⟨_,⟨n,u,hu,rfl⟩,eq⟩ :=
    (dense_localGal hg).exists_mem_open (lc.isOpen_fiber (tag v)) ⟨v,rfl⟩
  have h : x (τ (g^n*u)) = y (τ (g^n*u)) := by
    rw [map_mul,hx.2,hy.2,pow,inert u hu]
  exact (congrArg Prod.fst (show tag (g^n*u) = tag v from eq)).symm.trans
    (h.trans (congrArg Prod.snd eq))

end QACorner
#print axioms QACorner.local_ext
