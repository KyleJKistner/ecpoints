import MRField.Release.ScoutIndep

/-!
# A corrected bilinear form on each finite parameter kernel

Choice is only used to give the function a value. The calculation at
any pair of preimages shows independence and all the formulas on the
finite level. A scalar that kills the first input kills the answer.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4200
namespace MRScout.Normal
open MRField Orbit DiscreteAction Function
open scoped Classical
variable {M Z : Type} [AddCommGroup M] [AddCommGroup Z] {b : M → M → Z}
  {p a r e : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {ρ : DiscreteAction G (Points p a M)}
local notation "V" => Points p a M
local notation "D" => delta p a M
local notation "B" => block p a M
local notation "N" => p^(r+1)

structure Level (ρ : DiscreteAction G (Points p a M)) (r : ℕ) where
  one : First ρ (delta p a M) (p^(r+1)) r
  two : Surjective (block p a M)
  div : Surjective (fun x : Points p a M => p^(r+1) • x)
  kill : ∀ x : Points p a M, (delta p a M ^ r) x = 0 → p^r • x = 0

theorem prepare (hr : Ramified ρ D p e) (div : ∀ k : ℕ, 0 < k → Surjective (fun x : V => k • x))
    (r : ℕ) : Nonempty (Level ρ r) := by
  obtain ⟨f⟩ := first hr (div _ hp.out.pos) r
  exact ⟨f,block_surj p a (div _ hp.out.pos),div _ (pow_pos hp.out.pos _),fun _ => hr.killed⟩

variable (l : Level ρ r)

def pair (b : M → M → Z) (x y : V) :=
  total b (l.one.onto x).choose (l.two y).choose

theorem evaluate (hb : Form N b) (x y : V)
    (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0)
    (u v : V) (hu : l.one.H u = x) (hv : B v = y) :
    pair l b x y = total b u v := by
  have h₁ := (l.one.onto x).choose_spec
  have h₂ := (l.two y).choose_spec
  exact independent hb l.one l.div _ _ _ _
    (first_kill l.one _ (by rw [h₁,hx]))
    (second_kill _ (by rw [h₂];exact l.kill y hy))
    (first_kill l.one u (by rw [hu,hx]))
    (second_kill v (by rw [hv];exact l.kill y hy))
    (by rw [h₂,hy]) (h₁.trans hu.symm) (h₂.trans hv.symm)

theorem left (hb : Form N b) (x y z : V)
    (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0) (hz : (D ^ r) z = 0) :
    pair l b (x+y) z = pair l b x z + pair l b y z := by
  obtain ⟨u,hu⟩ := l.one.onto x
  obtain ⟨v,hv⟩ := l.one.onto y
  obtain ⟨w,hw⟩ := l.two z
  rw [evaluate l hb (x+y) z (by rw [map_add,hx,hy,add_zero]) hz (u+v) w
    (by rw [map_add,hu,hv]) hw,evaluate l hb x z hx hz u w hu hw,
    evaluate l hb y z hy hz v w hv hw]
  exact left_add hb u v w (first_kill l.one _ (by rw [hu,hx])) (first_kill l.one _ (by rw [hv,hy]))
    (second_kill w (by rw [hw];exact l.kill z hz))

theorem right (hb : Form N b) (x y z : V)
    (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0) (hz : (D ^ r) z = 0) :
    pair l b x (y+z) = pair l b x y + pair l b x z := by
  obtain ⟨u,hu⟩ := l.one.onto x
  obtain ⟨v,hv⟩ := l.two y
  obtain ⟨w,hw⟩ := l.two z
  rw [evaluate l hb x (y+z) hx (by rw [map_add,hy,hz,add_zero]) u (v+w)
    hu (by rw [map_add,hv,hw]),evaluate l hb x y hx hy u v hu hv,
    evaluate l hb x z hx hz u w hu hw]
  exact right_add hb u v w (first_kill l.one _ (by rw [hu,hx]))
    (second_kill v (by rw [hv];exact l.kill y hy))
    (second_kill w (by rw [hw];exact l.kill z hz))

theorem zero (hb : Form N b) (y : V) (hy : (D ^ r) y = 0) : pair l b 0 y = 0 := by
  have eq := left l hb 0 0 y (map_zero _) (map_zero _) hy
  rw [zero_add] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

theorem exponent (hb : Form N b) (x y : V) (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0)
    {d : ℕ} (hd : d • x = 0) : d • pair l b x y = 0 := by
  have hs (m : ℕ) : pair l b (m • x) y = m • pair l b x y := by
    induction m with
    | zero => rw [zero_smul,zero_smul,zero l hb y hy]
    | succ m ih =>
      rw [succ_nsmul,succ_nsmul,left l hb _ _ _ (by rw [map_nsmul,hx,smul_zero]) hx hy,ih]
  rw [← hs,hd,zero l hb y hy]

theorem bilinear (hb : Form N b) : ∃ c : level D r →+ level D r →+ Z,
    ∀ x y, c x y = pair l b x.val y.val := by
  let f (x : level D r) : level D r →+ Z :=
    AddMonoidHom.mk' (fun y => pair l b x.val y.val)
      (fun y z => right l hb _ _ _ x.property y.property z.property)
  exact ⟨AddMonoidHom.mk' f (fun x y => AddMonoidHom.ext (fun z =>
    left l hb _ _ _ x.property y.property z.property)),fun _ _ => rfl⟩

end MRScout.Normal
#print axioms MRScout.Normal.prepare
#print axioms MRScout.Normal.evaluate
#print axioms MRScout.Normal.exponent
#print axioms MRScout.Normal.bilinear
