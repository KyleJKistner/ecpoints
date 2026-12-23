import MRField.Release.ScoutLatTest
import MRField.Release.ScoutLatAdjoint

/-!
# Only finite-level realization of a coefficient operator is needed

The Galois-equivariant endomorphism of the ambient group can depend
on the level. No extension of a p-adic idempotent to all points is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
namespace Primary
variable {p : ℕ}
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent M p)
local notation "A" => operator p D
variable {e d₀ : AddMonoid.End (AddCommGroup.primaryComponent M p)}

def Realized (ρ : DiscreteAction G M) (D : AddMonoid.End M) (e : AddMonoid.End X) : Prop :=
  ∀ n : ℕ, ∃ T : AddMonoid.End M, ρ.stable T ∧
    ∀ x : X, (operator p D ^ n) x = 0 → j (e x) = T (j x)

theorem realized_of_end (g : AddMonoid.End M) (h : ρ.stable g) : Realized (p := p) ρ D (operator p g) :=
  fun _ => ⟨g,h,fun _ _ => rfl⟩

theorem Realized.add (he : Realized ρ D e) (hf : Realized ρ D d₀) :
    Realized ρ D (e+d₀) := by
  intro n
  obtain ⟨T,t,ht⟩ := he n
  obtain ⟨V,v,hv⟩ := hf n
  refine ⟨T+V,fun g => (t g).add_right (v g),fun x hx => ?_⟩
  change j (e x + d₀ x) = T (j x) + V (j x)
  rw [map_add,ht x hx,hv x hx]

theorem Realized.move (he : Realized ρ D e) (hd : ρ.stable D) (i : ℕ) :
    Realized ρ D (A^i * e) := by
  intro n
  obtain ⟨T,t,ht⟩ := he n
  refine ⟨D^i*T,fun g => (hd.pow i g).mul_right (t g),fun x hx => ?_⟩
  change j ((A^i) (e x)) = (D^i) (T (j x))
  rw [unwrap_pow,ht x hx]

theorem Realized.commutes {m : ℕ} (he : Realized ρ D e)
    (hd : Ramified ρ D p m) : (action p ρ).stable e := by
  intro g
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n,hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  have kx : (A^(m*n)) x = 0 := (killed p).mpr ((Loss.exact_power hd n x.val).mpr hn)
  obtain ⟨T,t,ht⟩ := he (m*n)
  apply Subtype.ext
  change ρ.act g (j (e x)) = j (e ((action p ρ).act g x))
  rw [ht x kx,ht _ (Pass.levelled (stable p hd.stable) g kx)]
  exact DFunLike.congr_fun (t g).eq (j x)

variable {a : Scale (operator p D) E l}

def Returns (ρ : DiscreteAction G M) (a : Scale (operator p D) E l) : Prop :=
  Realized ρ D (a.back.comp a.out)

theorem project (u : Projector A l) (he : Realized ρ D u.e) : Returns ρ u.scale := he

theorem change (u : Projector A l) (I : Index u.operator t)
    (he : Realized ρ D u.e) (hd : ρ.stable D) : Returns ρ (u.first I) := by
  have eq : ((u.first I).back.comp (u.first I).out : AddMonoid.End X) = A^t * u.e :=
    AddMonoidHom.ext fun x => u.scale.back_pow t (u.scale.out x)
  unfold Returns
  rw [eq]
  exact he.move hd t

theorem reindex (i : Coordinates E F) (h : Returns ρ a) : Returns ρ (i.reindex a) := by
  have eq : (i.reindex a).back.comp (i.reindex a).out = a.back.comp a.out :=
    AddMonoidHom.ext (i.back_out a)
  unfold Returns
  rw [eq]
  exact h

theorem Returns.test (h : Returns ρ a) (lift : N →+ W) (z : G → X)
    (hz : ∀ g, (A^r) (z g) = 0) (good : ∃ pt, ∀ g, j (z g) = ρ.boundary pt g) :
    Test ρ lift ((j).comp a.back) (fun g => lift (a.out (z g))) := by
  obtain ⟨pt,hpt⟩ := good
  obtain ⟨T,hT,eq⟩ := h r
  refine ⟨T pt,fun g => ⟨a.out (z g),rfl,?_⟩⟩
  exact (eq _ (hz g)).trans ((congrArg T (hpt g)).trans (ρ.boundary_map hT pt g).symm)

end Primary
end MRScout.Lattice
#print axioms MRScout.Lattice.Primary.Realized.commutes
#print axioms MRScout.Lattice.Primary.change
#print axioms MRScout.Lattice.Primary.reindex
#print axioms MRScout.Lattice.Primary.Returns.test
