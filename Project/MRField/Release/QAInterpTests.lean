import MRField.Release.QAInterpGrid

/-! A uniform finite list chosen before sampling any options, and the actual
two-direction cancellation of recorded inertia and common evaluations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QAInterp
open MRChecks.Power MRChecks.Raw Finset
open scoped Classical
variable {G T R : Type} [AddCommGroup T] [CommRing R] [Module R T] (π : R)

abbrev Dig (π : R) (n : ℕ) (T : Type) [AddCommGroup T] [Module R T] :=
  T ⧸ multiples π n T

theorem finite_digits [Finite (Dig π 1 T)] (n : ℕ) : Finite (Dig π n T) := by
  induction n with
  | zero =>
    have h : ∀ x : Dig π 0 T, x = 0 := by
      intro x
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,by simp⟩
    exact Finite.of_injective (fun _ => ()) (fun a b _ => (h a).trans (h b).symm)
  | succ n ih =>
    let rep := Function.surjInv (Submodule.Quotient.mk_surjective (multiples π 1 T))
    let f : Dig π 1 T × Dig π n T → Dig π (n+1) T :=
      fun z => Submodule.Quotient.mk (rep z.1 + π •
        Function.surjInv (Submodule.Quotient.mk_surjective (multiples π n T)) z.2)
    apply Finite.of_surjective f
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h : y - rep (Submodule.Quotient.mk y) ∈ multiples π 1 T :=
      (Submodule.Quotient.eq _).mp (Function.surjInv_eq
        (Submodule.Quotient.mk_surjective _) _).symm
    obtain ⟨w,hw⟩ := h
    rw [pow_one] at hw
    refine ⟨⟨Submodule.Quotient.mk y,Submodule.Quotient.mk w⟩,?_⟩
    have h' := (Submodule.Quotient.eq (multiples π n T)).mp
      (Function.surjInv_eq (Submodule.Quotient.mk_surjective _) (Submodule.Quotient.mk w))
    obtain ⟨q,hq⟩ := h'
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨q,?_⟩
    dsimp only [f]
    rw [pow_succ',mul_smul,← hq,smul_sub,← hw]
    abel

/-- Each nontrivial evaluation cuts the kernel size by at least a factor of two. -/
theorem select [Nonempty G] (d : ℕ) (H : AddSubgroup (G → T)) [Finite H]
    (bound : Nat.card H ≤ 2^d) :
    ∃ list : Fin d → G, ∀ x ∈ H, (∀ j, x (list j) = 0) → x = 0 := by
  classical
  induction d generalizing H with
  | zero =>
    have h := (Nat.card_eq_one_iff_unique.mp (show Nat.card H = 1 by
      have := Nat.card_pos (α := H)
      rw [pow_zero] at bound
      omega)).1
    exact ⟨Fin.elim0,fun x hx _ => congrArg Subtype.val (h.elim (⟨x,hx⟩ : H) 0)⟩
  | succ d ih =>
    by_cases h : ∀ x ∈ H, x = 0
    · exact ⟨fun _ => Classical.arbitrary G,fun x hx _ => h x hx⟩
    push Not at h
    obtain ⟨x,hx,hn⟩ := h
    obtain ⟨g,hg⟩ : ∃ g, x g ≠ 0 := by
      by_contra! he
      exact hn (funext he)
    let K := H ⊓ (Pi.evalAddMonoidHom (fun _ : G => T) g).ker
    have le : K ≤ H := inf_le_left
    have : Finite K := Finite.of_injective (AddSubgroup.inclusion le)
      (AddSubgroup.inclusion_injective le)
    have lt : Nat.card K < Nat.card H := by
      by_contra! ge
      have hk : x ∈ K := (AddSubgroup.eq_of_le_of_card_ge le ge).symm ▸ hx
      exact hg hk.2
    obtain ⟨m,hm⟩ := AddSubgroup.card_dvd_of_le le
    have two : 2 ≤ m := by
      by_contra! small
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simp_all
    have b : Nat.card K ≤ 2^d := by
      have e := Nat.mul_le_mul_left (Nat.card K) two
      rw [pow_succ] at bound
      omega
    obtain ⟨f,hf⟩ := ih K b
    refine ⟨Fin.cons g f,fun y hy hz => hf y ⟨hy,?_⟩ ?_⟩
    · change y g = 0
      simpa using hz 0
    intro i
    simpa using hz i.succ

theorem pi_mem {I : Type} {x : I → T} {n : ℕ} :
    x ∈ multiples π n (I → T) ↔ ∀ i, x i ∈ multiples π n T := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨y i,rfl⟩
  intro h
  choose y hy using (show ∀ i, ∃ y : T, x i = π^n • y from h)
  exact ⟨y,funext hy⟩

theorem pi_regular {I : Type} (hr : regular π T) : regular π (I → T) :=
  fun n _ _ h => funext fun i => hr n (congrFun h i)

variable {l M d n : ℕ} (τ : Fin l → Fin M → G) (list : Fin d → G)

abbrev Color (π : R) (n l d : ℕ) (T : Type) [AddCommGroup T] [Module R T] :=
  (Fin l → Dig π n T) × (Fin d → Dig π n T)

theorem finite_color [Finite (Dig π 1 T)] (n l d : ℕ) : Finite (Color π n l d T) := by
  have := finite_digits (T := T) π n
  infer_instance

def color (n : ℕ) (w : Fin l → Fin M) (x : G → T) : Color π n l d T :=
  (fun i => Submodule.Quotient.mk (x (τ i (w i))),
   fun j => Submodule.Quotient.mk (x (list j)))

abbrev Slot (l M d : ℕ) := (Fin l × Fin M) ⊕ Fin d

def readAt : Slot l M d → G := Sum.elim (Function.uncurry τ) list

def test : (G → T) →ₗ[R] (Slot l M d → T) :=
  LinearMap.pi fun i => LinearMap.proj (readAt τ list i)

variable (u v : Fin l → Fin M) (D : Finset (Fin l)) (x : Finset (Fin l) → G → T)

def Mono (n : ℕ) := ∀ S ⊆ D, ∀ U ⊆ D,
  color π τ list n (vertex u v S) (x S) = color π τ list n (vertex u v U) (x U)

def Absent := ∀ S ⊆ D, ∀ i j, vertex u v S i ≠ j → x S (τ i j) = 0

theorem colors (prec : #D ≤ n) (hc : Mono π τ list u v D x n)
    (ha : Absent τ u v D x) (B U : Finset (Fin l))
    (sub : B ∪ U ⊆ D) (_dis : Disjoint B U) (two : #U = 2) :
    test τ list (R := R) (diff (fun S => π • x S) B U) ∈
      multiples π (#D) (Slot l M d → T) := by
  apply (pi_mem π).mpr
  intro s
  apply weaken π prec
  let g := readAt τ list s
  let safe := fun a : Fin l => ∀ i j, s = Sum.inl (i,j) → a ≠ i
  have step_ok (a : Fin l) (hs : safe a) (S : Finset (Fin l))
      (h : insert a S ⊆ D) : π • x (insert a S) g - π • x S g ∈ multiples π n T := by
    rw [← smul_sub]
    apply Submodule.smul_mem
    apply (Submodule.Quotient.eq _).mp
    have he := hc _ h _ ((subset_insert _ _).trans h)
    cases s with
    | inr j => exact congrFun (congrArg Prod.snd he) j
    | inl z =>
      obtain ⟨i,j⟩ := z
      have hi : vertex u v (insert a S) i = vertex u v S i := by
        simp [vertex,Ne.symm (hs i j rfl)]
      change Submodule.Quotient.mk (x _ (τ i j)) = Submodule.Quotient.mk (x _ (τ i j))
      by_cases hj : vertex u v S i = j
      · subst j
        have e := congrFun (congrArg Prod.fst he) i
        simp only [color,hi] at e
        exact e
      rw [ha _ h i j (hi ▸ hj),ha _ ((subset_insert _ _).trans h) i j hj]
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp two
  obtain ⟨a,b,hab,hs,eq⟩ : ∃ a b, a ≠ b ∧ safe a ∧ ({i,j} : Finset _) = {b,a} := by
    by_cases h : safe j
    · exact ⟨j,i,hij.symm,h,rfl⟩
    refine ⟨i,j,hij,?_,pair_comm _ _⟩
    intro r z he hi
    apply h
    intro q y hy
    have e := congrArg Prod.fst (Sum.inl.inj (he.symm.trans hy))
    exact fun hq => hij (hi.trans (e.trans hq.symm))
  rw [eq,union_insert,union_singleton] at sub
  change diff (fun S => π • x S) B {i,j} g ∈ multiples π n T
  rw [eq,step _ _ _ b (by simp [hab.symm]),show ({a} : Finset _) = insert a ∅ from rfl,step _ _ _ a (notMem_empty _),
    step _ B _ a (notMem_empty _)]
  simp only [empty_diff,Pi.sub_apply,Pi.smul_apply]
  exact Submodule.sub_mem _ (step_ok a hs _ (by rw [insert_comm]; exact sub))
    (step_ok a hs _ ((subset_insert _ _).trans sub))

end QAInterp
#print axioms QAInterp.finite_color
#print axioms QAInterp.select
#print axioms QAInterp.colors
