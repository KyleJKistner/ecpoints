import MRField.Release.ScoutLatMaximal

/-!
# A partial matching on the first kernels extends to a homomorphism

An isomorphism on the first kernels suffices for bijectivity on the
whole parameter-primary module. No rank or freeness theorem is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice.Graph
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {p a : ℕ}
variable {H I : AddSubgroup (M × N)}

def Exhausts (D : AddMonoid.End M) : Prop := ∀ x, ∃ n : ℕ, (D^n) x = 0

theorem Exhausts.descend (h : Exhausts D) (f : Scale D E l) : Exhausts E := by
  intro y
  obtain ⟨x,rfl⟩ := f.onto y
  obtain ⟨n,hn⟩ := h x
  exact ⟨n,f.lower hn⟩

theorem lift_induction (ex : Exhausts D) {P : M → Prop}
    (h₀ : P 0) (down : ∀ x, P (D x) → P x) : ∀ x, P x := by
  intro x
  obtain ⟨n,hn⟩ := ex x
  induction n generalizing x with
  | zero => rw [pow_zero,AddMonoid.End.one_apply] at hn;exact hn.symm ▸ h₀
  | succ n ih => exact down x (ih _ (by rw [← end_mul,← pow_succ,hn]))

def start (i : D.ker ≃+ E.ker) : AddSubgroup (M × N) :=
  (D.ker.subtype.prod (E.ker.subtype.comp i.toAddMonoidHom)).range

theorem seed (i : D.ker ≃+ E.ker) (x : D.ker) : (x.val,(i x).val) ∈ start i := ⟨x,rfl⟩

theorem initial (i : D.ker ≃+ E.ker) : Good D E (start i) where
  stable z hz := by
    obtain ⟨x,rfl⟩ := hz
    change (D x.val,E (i x).val) ∈ start i
    rw [show D x.val = 0 from x.property,show E (i x).val = 0 from (i x).property]
    exact (start i).zero_mem
  unique y hy := by
    obtain ⟨x,hx⟩ := hy
    have h : x = 0 := Subtype.ext (congrArg Prod.fst hx)
    have e : (i x).val = y := congrArg Prod.snd hx
    rw [← e,h,map_zero];rfl

theorem total (h : Good D E H) (dom : ∀ x, x ∈ domain H) :
    ∃ f : M →+ N, (∀ x, f (D x) = E (f x)) ∧ ∀ x y, (x,y) ∈ H → f x = y := by
  choose f hf using fun x => mem.mp (dom x)
  have sum (x y : M) : f (x+y) = f x + f y := h.agree (hf _) (H.add_mem (hf x) (hf y))
  exact ⟨AddMonoidHom.mk' f sum,fun x => h.agree (hf _) (h.stable _ (hf x)),
    fun x _ hy => h.agree (hf x) hy⟩

theorem bijective (i : D.ker ≃+ E.ker) (s : Surjective D)
    (ex : Exhausts D) (ey : Exhausts E) (f : M →+ N)
    (eq : ∀ x, f (D x) = E (f x)) (match₀ : ∀ x : D.ker, f x.val = (i x).val) :
    Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    refine lift_induction ex (P := fun x => f x = 0 → x = 0) (fun _ => rfl) ?_
    intro x ih hx
    have hd : D x = 0 := ih (by rw [eq,hx,map_zero])
    have h₀ : i ⟨x,hd⟩ = i 0 := by
      rw [map_zero]
      exact Subtype.ext ((match₀ ⟨x,hd⟩).symm.trans hx)
    exact congrArg Subtype.val (i.injective h₀)
  · refine lift_induction ey (P := fun y => ∃ x, f x = y) ⟨0,map_zero f⟩ ?_
    intro y ih
    obtain ⟨x,hx⟩ := ih
    obtain ⟨z,rfl⟩ := s x
    have h : E (y-f z) = 0 := by rw [map_sub,← eq,hx,sub_self]
    obtain ⟨t,ht⟩ := i.surjective ⟨y-f z,h⟩
    exact ⟨t.val+z,by rw [map_add,match₀,ht];exact sub_add_cancel _ _⟩

variable [Fact p.Prime]
theorem lift (hd : poly p a D = 0) (he : poly p a E = 0)
    (sd : Surjective D) (se : Surjective E) (ex : Exhausts D) (ey : Exhausts E)
    (i : D.ker ≃+ E.ker) :
    ∃ f : M ≃+ N, (∀ x, f (D x) = E (f x)) ∧ ∀ x : D.ker, f x.val = (i x).val := by
  obtain ⟨S,inc,hs⟩ := maximal (initial i)
  have dom : ∀ x, x ∈ domain S :=
    lift_induction ex (P := fun x => x ∈ domain S) (domain S).zero_mem (previous hs hd he se)
  obtain ⟨f,eq,hf⟩ := total hs.1 dom
  have hi (x : D.ker) : f x.val = (i x).val := hf _ _ (inc (seed i x))
  exact ⟨AddEquiv.ofBijective f (bijective i sd ex ey f eq hi),eq,hi⟩

end MRScout.Lattice.Graph
#print axioms MRScout.Lattice.Graph.initial
#print axioms MRScout.Lattice.Graph.bijective
#print axioms MRScout.Lattice.Graph.lift
