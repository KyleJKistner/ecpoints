import MRField.Release.QAInterpTests

/-! The list is chosen using only the untwisted residual space. The common
local tests consist of a submodule on cochains (e.g. a pullback along
restriction) and a fixed set of inertia evaluations away from the support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QAInterp
open MRChecks.Power MRChecks.Raw MRChecks.Interpolation Finset
open scoped Classical
section
variable {G R T : Type} [CommRing R] [AddCommGroup T] [Module R T] (π : R)

/-- Saturation allows the input local conditions to be specified on integral
representatives, with no denominators prescribed. -/
def sat (L : Submodule R T) : Submodule R T where
  carrier := {x | ∃ m : ℕ, π^m • x ∈ L}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [smul_add,pow_add,mul_smul,mul_smul,smul_comm (π^a) _ x]
    exact L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)
  smul_mem' := by
    rintro c x ⟨a,h⟩
    exact ⟨a,by rw [smul_comm]; exact L.smul_mem _ h⟩

def vanish (R : Type) [CommRing R] (T : Type) [AddCommGroup T] [Module R T]
    (I : Set G) : Submodule R (G → T) where
  carrier := {x | ∀ g ∈ I, x g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy g h => by simp [hx g h,hy g h]
  smul_mem' := fun c x hx g h => by simp [hx g h]

def reduce : (G → T) →ₗ[R] (G → Dig π 1 T) :=
  LinearMap.pi fun g => (multiples π 1 T).mkQ.comp (LinearMap.proj g)

def common (L : Submodule R (G → T)) (I : Set G) := sat π L ⊓ vanish R T I

theorem common_sat (reg : regular π T) (L : Submodule R (G → T)) (I : Set G)
    (m : ℕ) (x : G → T) (h : π^m • x ∈ common π L I) : x ∈ common π L I := by
  obtain ⟨⟨a,ha⟩,hb⟩ := h
  refine ⟨⟨a+m,by rwa [pow_add,mul_smul]⟩,fun g hg => reg m ?_⟩
  exact (hb g hg).trans (smul_zero _).symm

variable [Group G] (ρ : G →* Module.End R T) (L : Submodule R (G → T)) (I : Set G)

/-- Reduction of integral cochains satisfying the common finite conditions,
the untwisted crossed equations and the fixed inertia tests modulo π. -/
def residual : AddSubgroup (G → Dig π 1 T) :=
  let Z : Submodule R (G → T) := (sat π L ⊔ multiples π 1 (G → T)) ⊓
    (⨅ g ∈ I, (multiples π 1 T).comap (LinearMap.proj g)) ⊓
    (⨅ g, ⨅ h, (multiples π 1 T).comap
      ((ρ g).comp (LinearMap.proj h) + ((LinearMap.proj g : (G → T) →ₗ[R] T) - LinearMap.proj (g*h))))
  (Z.map (reduce π)).toAddSubgroup

def Detects {d : ℕ} (list : Fin d → G) :=
  ∀ x ∈ residual π ρ L I, (∀ i, x (list i) = 0) → x = 0

theorem choose_list {d : ℕ} [Finite (residual π ρ L I)]
    (bound : Nat.card (residual π ρ L I) ≤ 2^d) :
    ∃ list : Fin d → G, Detects π ρ L I list :=
  select d _ bound
end

open MRField MRField.Orbit SAV
variable {k : Type} [Field k] [NumberField k] {m p t l M d n : ℕ} [hp : Fact p.Prime]
    (F : Grid k p m t l M) (u v : Fin l → Fin M) (sign : Indices p t →* Indices p t)
    {T : Type} [AddCommGroup T] [Module (Coeff.O p t) T]
    (ρ : GK k →* Module.End (Coeff.O p t) T)
    (L : Submodule (Coeff.O p t) (GK k → T)) (I : Set (GK k))
    (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)

def away {G : Type} (I : Set G) (τ : Fin l → Fin M → G) :=
  I \ Set.range (Function.uncurry τ)

theorem residual_eq (S : Finset (Fin l)) (x : GK k → T) (g h : GK k)
    (he : base F u v sign ρ S g (x h) + (x g - x (g*h)) ∈ multiples (Coeff.pi p t) 1 T) :
    ρ g (x h) + (x g - x (g*h)) ∈ multiples (Coeff.pi p t) 1 T := by
  have hv : base F u v sign ρ S g (x h) - ρ g (x h) ∈ multiples (Coeff.pi p t) 1 T := by
    refine ⟨digit (rot F u v sign S g) • ρ g (x h),?_⟩
    change scalar p t (rot F u v sign S g) • ρ g (x h) - _ = _
    rw [← digit_eq,add_smul,one_smul,add_sub_cancel_left,pow_one,mul_smul]
  rw [add_comm (ρ g (x h))]
  simpa only [add_sub_sub_cancel] using (multiples (Coeff.pi p t) 1 T).sub_mem he hv

theorem detector (detect : Detects (Coeff.pi p t) ρ L I list) (D : Finset (Fin l))
    (B U : Finset (Fin l)) (sub : B ∪ U ⊆ D) (dis : Disjoint B U)
    (x : GK k → T)
    (loc : x ∈ common (Coeff.pi p t) L (away I τ) ⊔ multiples (Coeff.pi p t) 1 (GK k → T))
    (van : test τ list (R := Coeff.O p t) x ∈ multiples (Coeff.pi p t) 1 (Slot l M d → T))
    (eq : ∀ e : GK k × GK k,
      MRChecks.Action.factor (Coeff.pi p t) (slope F u v sign e.1) U D.toList •
      left F u v sign ρ B e x + right (p := p) (t := t) e x ∈ multiples (Coeff.pi p t) 1 T) :
    x ∈ multiples (Coeff.pi p t) 1 (GK k → T) := by
  have tests := (pi_mem _).mp van
  have mem : reduce (Coeff.pi p t) x ∈ residual (Coeff.pi p t) ρ L I := by
    refine Submodule.mem_map.mpr ⟨x,⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp loc
      exact Submodule.mem_sup.mpr ⟨y,hy.1,z,hz,h⟩
    · refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun hg => ?_
      change x g ∈ multiples (Coeff.pi p t) 1 T
      by_cases h : g ∈ Set.range (Function.uncurry τ)
      · obtain ⟨z,rfl⟩ := h
        exact tests (.inl z)
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp loc
      rw [Pi.add_apply,hy.2 g ⟨hg,h⟩,zero_add]
      exact (pi_mem _).mp hz g
    refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun h => ?_
    apply residual_eq F u v sign ρ (B ∪ U) x g h
    have e := eq (g,h)
    rw [identity F u v sign ρ B U dis _ D.nodup_toList
      (by rw [toList_toFinset]; exact subset_union_right.trans sub)] at e
    exact e
  have hz := detect _ mem (fun i => (Submodule.Quotient.mk_eq_zero _).mpr (tests (.inr i)))
  exact (pi_mem _).mpr fun g => (Submodule.Quotient.mk_eq_zero _).mp (congrFun hz g)

variable (D : Finset (Fin l)) (x : Finset (Fin l) → GK k → T)

/-- All input checks now concern vertices, one fixed residual group and its
list, and equality of the finite records. -/
theorem tests (reg : regular (Coeff.pi p t) T)
    (detect : Detects (Coeff.pi p t) ρ L I list)
    (prec : #D ≤ n) (hc : Mono (Coeff.pi p t) τ list u v D x n)
    (ha : Absent τ u v D x)
    (hx : ∀ S ⊆ D, Cross F u v sign ρ S (x S))
    (hl : ∀ S ⊆ D, x S ∈ L)
    (hu : ∀ S ⊆ D, ∀ g ∈ away I τ, x S g = 0) :
    MRChecks.Integrality.Tests (Coeff.pi p t) D (fun S => Coeff.pi p t • x S)
      LinearMap.id (common (Coeff.pi p t) L (away I τ)) (test τ list)
      (fun e => slope F u v sign e.1) (left F u v sign ρ) (right (p := p) (t := t)) where
  regularN := reg
  regularV := pi_regular _ reg
  saturated := common_sat _ reg _ _
  local_ok := by
    intro S hS
    apply Submodule.mem_sup_left
    exact Submodule.smul_mem (common (Coeff.pi p t) L (away I τ)) _
      (show x S ∈ _ from ⟨⟨0,by simpa using hl S hS⟩,hu S hS⟩)
  scaled := fun S _ => ⟨x S,by rw [pow_one]⟩
  colors := colors _ τ list u v D x prec hc ha
  equation := equation F u v sign ρ D x hx
  detector := detector F u v sign ρ L I τ list detect D

end QAInterp
#print axioms QAInterp.choose_list
#print axioms QAInterp.detector
#print axioms QAInterp.tests
