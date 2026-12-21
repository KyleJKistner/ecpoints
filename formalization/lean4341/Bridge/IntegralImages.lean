import Bridge.IntegralLimit

/-!
# An integral presentation from arbitrarily deep finite presentations

Maps from the finite free module need not be compatible at different
levels. An ultrafilter selects a limit map. Its kernel is the closed
image of the given relations, by testing modulo every power.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ECPoints.Global.Adic
open Function Filter Module Selmer Selmer.KummerPreimage Selmer.Duality
open scoped Classical

variable {J : Type} [CommRing J] {M N : Type*} [AddCommGroup M] [Module J M]
  [AddCommGroup N] [Module J N] {π : J} {I : Type} [Fintype I]

local notation "U" => (hyperfilter ℕ : Filter ℕ)

theorem HasLimits.linear (lim : HasLimits π M) (sep : Separates π M)
    (f : ℕ → ((I → J) →ₗ[J] M)) :
    ∃ F : (I → J) →ₗ[J] M, ∀ k : ℕ, ∀ᶠ n in U,
      (reduce π M k).comp (f n) = (reduce π M k).comp F := by
  choose g hg using fun v => lim (fun n => f n v)
  let F : (I → J) →ₗ[J] M :=
    { toFun := g
      map_add' := by
        intro x y
        apply sep.eq
        intro k
        obtain ⟨n,hs,hx,hy⟩ := ((hg (x+y) k).and ((hg x k).and (hg y k))).exists
        rw [map_add,← hx,← hy,← map_add,← map_add,hs]
      map_smul' := by
        intro a x
        apply sep.eq
        intro k
        obtain ⟨n,hs,hx⟩ := ((hg (a • x) k).and (hg x k)).exists
        rw [RingHom.id_apply,map_smul,← hx,← map_smul,← map_smul,hs] }
  let b := Pi.basisFun J I
  refine ⟨F,fun k => ?_⟩
  filter_upwards [eventually_all.mpr fun i => hg (b i) k] with n hn
  exact b.ext hn

variable {X : Type*} [AddCommGroup X] [Module J X] (A : X →ₗ[J] X)

/-- Congruence presentation by A at level k, with generators in M. -/
def Relations (π : J) (k : ℕ) (f : X →ₗ[J] M) : Prop :=
  ∀ v, reduce π M k (f v) = 0 ↔ ∃ w, reduce π X k v = reduce π X k (A w)

theorem kills (k : ℕ) (v : M) : reduce π M k (π^k • v) = 0 :=
  (reduce_zero π _ _).mpr ⟨v,rfl⟩

theorem Relations.descend {k n : ℕ} {f : X →ₗ[J] M} (h : Relations A π n f)
    (sur : Surjective f) (le : k ≤ n) : Relations A π k f := by
  intro v
  constructor
  · intro hv
    obtain ⟨y,hy⟩ := (reduce_zero π _ _).mp hv
    obtain ⟨x,rfl⟩ := sur y
    have ht : f (v - π^k • x) = 0 := by rw [map_sub,map_smul,hy,sub_self]
    obtain ⟨w,hw⟩ := (h _).mp (by rw [ht,map_zero])
    have he := reduce_mono π le hw
    rw [map_sub,kills,sub_zero] at he
    exact ⟨w,he⟩
  · rintro ⟨w,hw⟩
    have he : reduce π M n (f (A w)) = reduce π M n 0 := by
      rw [map_zero]
      exact (h _).mpr ⟨w,rfl⟩
    rw [reduce_map π f hw,reduce_mono π le he,map_zero]

variable {A}

theorem Relations.congr {k : ℕ} {f g : X →ₗ[J] M} (h : Relations A π k f)
    (he : (reduce π M k).comp f = (reduce π M k).comp g) : Relations A π k g := by
  intro v
  have eq : reduce π M k (f v) = reduce π M k (g v) := DFunLike.congr_fun he v
  rw [← eq,h]

theorem Relations.kernel {f : X →ₗ[J] M} (h : ∀ k, Relations A π k f)
    (lim : HasLimits π X) (sx : Separates π X) (sm : Separates π M) :
    LinearMap.ker f = LinearMap.range A := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · exact fun hv => lim.closed sx A v fun k => (h k v).mp (by rw [hv,map_zero])
  rintro ⟨w,rfl⟩
  exact sm _ fun k => (h k _).mpr ⟨w,rfl⟩

def Witness (A : X →ₗ[J] X) (π : J) (M : Type*) [AddCommGroup M] [Module J M]
    (k : ℕ) : Prop :=
  ∃ f : X →ₗ[J] M, Surjective f ∧ Relations A π k f

theorem lift (D : (I → J) →ₗ[J] (I → J)) (c : Complete π)
    (lim : HasLimits π J) (sj : Separates π J) (sm : Separates π M)
    (h : ∀ k, 0 < k → Witness D π M k) :
    Nonempty (((I → J) ⧸ LinearMap.range D) ≃ₗ[J] M) := by
  choose f sur rel using fun n => h (n+1) (Nat.succ_pos n)
  have lm := lim.pi.quotient (f 0) (sur 0)
  obtain ⟨F,hF⟩ := lm.linear sm f
  have onto : Surjective F := by
    apply sm.gen c
    obtain ⟨n,hn⟩ := (hF 1).exists
    rw [← hn]
    exact (Submodule.mkQ_surjective (LinearMap.range (LinearMap.lsmul J M (π^1)))).comp (sur n)
  have all (k : ℕ) : Relations D π k F := by
    obtain ⟨n,hn,lt⟩ := ((hF k).and ((eventually_ge_atTop k).filter_mono
      Nat.hyperfilter_le_atTop)).exists
    exact ((rel n).descend D (sur n) (lt.trans (Nat.le_succ n))).congr hn
  have ker := Relations.kernel all lim.pi (separates_pi sj) sm
  rw [← ker]
  exact ⟨LinearMap.quotKerEquivOfSurjective F onto⟩

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.lift
