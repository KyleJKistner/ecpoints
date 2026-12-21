import Selmer.Marking
import Selmer.KummerActionOld

/-!
# Two marks and the oriented direction
The global character is η₁ - η₀. At both sites the local invariant
is normalized with unramified character first, uniformizer second.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclotomic
open KummerAction Frobenius Boundary Inflation CochainLift OldPrimes LocalSwitch
open scoped Selmer.Pairing

variable {k F Γ Λ S W ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S} {v : S}

structure Mark (D : Roots k F) (L : Γ →* (F →+* F)) (A : Sites Γ S) (v : S) where
  e : ℕ
  site : Site D L A v (e*D.p+1)
  root : Uniformizer site.J e
  radical : Radical D (e*D.p+1)
  y : Generator A k v

namespace Mark
variable (M : Mark D L A v)

abbrev q := M.e*D.p+1

abbrev η : Direction Γ k := M.root.η M.radical L

def κ : Direction (A.D v) k where
  ψ g := M.radical.exponent L (A.loc v g)
  add := M.site.exponent_add M.radical

theorem inert (g : A.D v) (hg : g ∈ A.inertia v) :
    M.η.ψ (A.loc v g) = M.κ.ψ g :=
  M.root.at_inertia M.radical L _ (M.site.inertia g hg)

theorem unram {w : S} {r : ℕ} (C : Site D L A w r)
    (ne : M.q.Coprime r) (g : A.D w) (hg : g ∈ A.inertia w) :
    M.η.ψ (A.loc w g) = 0 :=
  M.root.off M.radical L C.J (mt (C.char _).mp (C.coprime ne)) _ (C.inertia g hg)

end Mark


structure Pair (D : Roots k F) (L : Γ →* (F →+* F)) (A : Sites Γ S) where
  first : Mark D L A A.q₀
  second : Mark D L A A.q₁
  coprime : first.q.Coprime second.q

namespace Pair
variable (P : Pair D L A) (R : Type*) [CommRing R] [Algebra k R]

def dir : Direction Γ R where
  ψ g := algebraMap k R (P.second.η.ψ g - P.first.η.ψ g)
  add g h := by rw [P.second.η.add,P.first.η.add,add_sub_add_comm,map_add]

theorem real [StarRing R] (g : Γ) : star ((P.dir R).ψ g) = (P.dir R).ψ g :=
  D.star_base _ _

theorem left (g : A.D A.q₀) (hg : g ∈ A.inertia A.q₀) :
    (P.dir R).ψ (A.loc A.q₀ g) + (1 : R) * algebraMap k R (P.first.κ.ψ g) = 0 := by
  simp only [dir, P.second.unram P.first.site P.coprime.symm g hg, P.first.inert g hg,
    zero_sub,map_neg,one_mul,neg_add_cancel]

theorem right (g : A.D A.q₁) (hg : g ∈ A.inertia A.q₁) :
    (P.dir R).ψ (A.loc A.q₁ g) + (-1 : R) * algebraMap k R (P.second.κ.ψ g) = 0 := by
  simp only [dir, P.first.unram P.second.site P.coprime g hg, P.second.inert g hg,
    sub_zero,neg_one_mul,add_neg_cancel]


include P in
theorem gen (v : S) (hv : v = A.q₀ ∨ v = A.q₁) :
    ∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a := by
  rcases hv with rfl | rfl
  · exact P.first.site.gen
  · exact P.second.site.gen

variable {old : Finset S} (B : Family D L A old)
def Apart : Prop :=
  ∀ w, (B.prime w).Coprime P.first.q ∧ (B.prime w).Coprime P.second.q

theorem old_unram (h : P.Apart B) (w : old) (a : A.D w) (ha : a ∈ A.inertia w) :
    (P.dir R).ψ (A.loc w a) = 0 := by
  simp only [dir, P.first.unram (B.site w) (h w).1.symm a ha,
    P.second.unram (B.site w) (h w).2.symm a ha, sub_self,map_zero]

variable {R} [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} (c : Cochain f Γ ι) (eqχ : c.χ = D.cyclo L (algebraMap k R))

def NewSites (v : S) : Prop :=
  c.Silent (A.σ v) ∧ ∀ a ∈ A.inertia v, let g := A.loc v a
    c.L g = 1 ∧ c.x g = 0 ∧ c.b g = 0


theorem marks (h : P.Apart B)
    (raw : ∀ l, l = A.q₀ ∨ l = A.q₁ → NewSites (A := A) c l)
    (l : S) (hl : l = A.q₀ ∨ l = A.q₁) :
    c.Silent (A.σ l) ∧ (B.kummer (algebraMap k R) eqχ).unramified c l := by
  obtain ⟨hs,hi⟩ := raw l hl
  refine ⟨hs,?_⟩
  rcases hl with rfl | rfl
  · exact B.unramified _ c eqχ P.first.site (fun w => (h w).1) hi
  · exact B.unramified _ c eqχ P.second.site (fun w => (h w).2) hi

variable {H : Sites Λ S} (s : Square H A) {N : Λ → Filter Λ}
  {O : ∀ w, H.D w → Filter (H.D w)} [Fintype S]
  (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O)

def Normalized (M : Mark D L A v) : Prop :=
  T.inv v (fun g h => M.y.y (s.r v g) * M.κ.ψ (s.r v h)) = 1


variable [FiniteDimensional k R] [DecidableEq S]

include eqχ in
theorem readings {t : R} (half : t+t=1)
    (kill : ∀ z : LocalOne A R, s.reduced (T.dual R) (0, localD A c.χ z) = 0)
    (h₀ : Normalized s T P.first) (h₁ : Normalized s T P.second)
    (v : S) (hv : v = A.q₀ ∨ v = A.q₁) :
    ∃ Y : Generator A R v,
      s.reduced (T.dual R) (0,Y.supported (A.atLocal (P.dir R) v) c.χ) = A.weight 1 v := by
  rcases hv with rfl | rfl
  · rw [Sites.weight,if_pos rfl]
    exact ⟨_, local_trace (P.dir R) c.χ P.first.y P.first.κ 1 s T kill
      (by rw [eqχ]; exact P.first.site.cyclotomic _) half (P.left R) h₀⟩
  · rw [Sites.weight,if_neg A.distinct.symm,if_pos rfl]
    exact ⟨_, local_trace (P.dir R) c.χ P.second.y P.second.κ (-1) s T kill
      (by rw [eqχ]; exact P.second.site.cyclotomic _) half (P.right R) h₁⟩

include eqχ in
omit [DecidableEq S] in
theorem descends :
    Subcomplex.Descends H ((Jet.chi c).comp s.π) (T.dual R) N O := by
  change Subcomplex.Descends H (TraceExtension.chi (c.χ.comp s.π)) _ N O
  rw [eqχ]
  exact T.dual_descends R

end Pair
end Selmer.Cyclotomic

#print axioms Selmer.Cyclotomic.Pair.marks
#print axioms Selmer.Cyclotomic.Pair.readings

