import MRField.Release.ScoutThetaField

/-!
# Kummer orthogonality with a finite permutation twist

The cyclic integral model is a subgroup of the permutation module.
A primitive inside that subgroup gives one in the permutation module
by forgetting the trace equation. No assumption on reduction is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5100
namespace MRScout.Cup
open Filter Topology OAI.NumberTheory.Transcendence Arith.CentralLift
open MRScout.Central
variable {K M : Type} [Field K] [AddCommGroup M] {n : ℕ}

def prod {I : Type} [Fintype I] (F : M → M → (AlgebraicClosure K)ˣ) (x y : I → M) : (AlgebraicClosure K)ˣ :=
  ∏ i, F (x i) (y i)

variable {I : Type} [Fintype I] {F : M → M → (AlgebraicClosure K)ˣ}

omit [Fintype I] in
theorem component {x : I → M} (hx : n • x = 0) (i : I) : n • x i = 0 :=
  congrFun hx i

theorem factor (h : Central.Factor n F) : Central.Factor n (prod (I := I) F) := by
  intro a x y hx hy
  rw [prod,prod,prod,prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h _ _ _ (component hx i) (component hy i)

omit [AddCommGroup M] in
theorem product (x y : I → M) :
    comm (prod F) x y = ∏ i, comm F (x i) (y i) := by
  simp only [Central.comm,prod,Finset.prod_div_distrib]

variable (F) (ρ : SAV.GK K → M →+ M)
def shift (σ : SAV.GK K → Equiv.Perm I) (g : SAV.GK K) (x : I → M) : I → M :=
  fun i => ρ g (x (σ g i))

variable {F ρ}

theorem moved {σ : SAV.GK K → Equiv.Perm I}
    (h : ∀ (g : SAV.GK K) x y, n • y = 0 → spin g (F x y) = F (ρ g x) (ρ g y))
    (g : SAV.GK K) (a x : I → M) (hx : n • x = 0) :
    spin g (prod F a x) = prod F (shift ρ σ g a) (shift ρ σ g x) := by
  rw [prod,prod,map_prod]
  refine Eq.trans ((Equiv.prod_comp (σ g) (fun i => spin g (F (a i) (x i)))).symm) ?_
  exact Finset.prod_congr rfl fun i _ => h g _ _ (component hx _)

omit [Fintype I] in
theorem step {σ : SAV.GK K → Equiv.Perm I}
    (mul : ∀ (g u : SAV.GK K) (v : M), ρ (g*u) v = ρ g (ρ u v))
    (law : ∀ (g u : SAV.GK K) (i : I), σ (g*u) i = σ u (σ g i))
    {a : I → M} {x : SAV.GK K → I → M} (ha : ∀ g, shift ρ σ g a = a + x g) (g u : SAV.GK K) :
    x (g*u) = x g + shift ρ σ g (x u) := by
  have e : shift ρ σ (g*u) a = shift ρ σ g (shift ρ σ u a) := by
    funext i
    simp only [shift,mul,law]
  have add : shift ρ σ g (a + x u) = shift ρ σ g a + shift ρ σ g (x u) := by
    funext i
    simp only [shift,Pi.add_apply,map_add]
  rw [ha (g*u),ha u,add,ha g,add_assoc] at e
  exact add_left_cancel e

theorem isotropic [CharZero K] {σ : SAV.GK K → Equiv.Perm I} (hn : 0 < n)
    (hf : Central.Factor n F)
    (he : ∀ (g : SAV.GK K) x y, n • y = 0 → spin g (F x y) = F (ρ g x) (ρ g y))
    (hp : ∀ x y, n • x = 0 → n • y = 0 → comm F x y ^ n = 1)
    (mul : ∀ (g u : SAV.GK K) (v : M), ρ (g*u) v = ρ g (ρ u v))
    (law : ∀ (g u : SAV.GK K) (i : I), σ (g*u) i = σ u (σ g i))
    {a b : I → M} {x y : SAV.GK K → I → M}
    (lx : IsLocallyConstant x) (ly : IsLocallyConstant y)
    (hx : ∀ g, n • x g = 0) (hy : ∀ g, n • y g = 0)
    (ha : ∀ g, shift ρ σ g a = a + x g) (hb : ∀ g, shift ρ σ g b = b + y g) :
    ∃ c : SAV.GK K → (AlgebraicClosure K)ˣ, IsLocallyConstant c ∧ (∀ g, c g ^ n = 1) ∧
      ∀ g u, c g * spin g (c u) / c (g*u) =
        ∏ i, comm F (x g i) (ρ g (y u (σ g i))) := by
  let B := prod (I := I) F
  let z (g : SAV.GK K) := theta B a b (x g) (y g)
  have lc : IsLocallyConstant z := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    filter_upwards [lx.eventually_eq g,ly.eventually_eq g] with u eu ev
    simp only [z,eu,ev]
  have bounds (v : I → M) (hv : n • v = 0) (g : SAV.GK K) : n • shift ρ σ g v = 0 := by
    funext i
    change n • ρ g (v (σ g i)) = 0
    rw [← map_nsmul,component hv,map_zero]
  refine Roots.normalize hn z lc _ ?_ ?_
  · intro g u
    have mv (v w : I → M) (hw : n • w = 0) :
        spin g (B v w) = B (shift ρ σ g v) (shift ρ σ g w) :=
      moved he g v w hw
    have add (v w : I → M) : shift ρ σ g (v+w) = shift ρ σ g v + shift ρ σ g w := by
      funext i
      simp only [shift,Pi.add_apply,map_add]
    have moved_z : spin g (z u) =
        theta B (a+x g) (b+y g) (shift ρ σ g (x u)) (shift ρ σ g (y u)) := by
      have hxy : n • (x u + y u) = 0 := by rw [smul_add,hx,hy,add_zero]
      rw [show z u = theta B a b (x u) (y u) from rfl,theta,map_div,map_mul,map_mul,
        mv _ _ hxy,mv _ _ (hx u),mv _ _ (hx u),mv _ _ (hy u),add,add,ha,hb,theta]
    rw [moved_z,show z (g*u) = theta B a b (x (g*u)) (y (g*u)) from rfl,
      step mul law ha,step mul law hb]
    exact (cup (factor hf) a b _ _ _ _ (hx g) (hy g)
      (bounds _ (hx u) g) (bounds _ (hy u) g)).trans (product _ _)
  · intro g u
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => hp _ _ (component (hx g) i) ?_
    rw [← map_nsmul,component (hy u),map_zero]

end MRScout.Cup
#print axioms MRScout.Cup.isotropic
