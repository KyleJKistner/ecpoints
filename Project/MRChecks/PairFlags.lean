import MRChecks.Twin

/-!
# Constructing both projected coordinates from the same face

Store sets of pairs, including their dependence on the evaluated group
element, before passing to spans. These sets may be inverse images from
a finite quotient. Each projection then gives the actual single list.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.PairFlags
open MRChecks.Scored MRChecks.Twin

variable {k p colors : ℕ} [Fact p.Prime] {L : Type}
    (D : Pairing p k colors L)

structure Joint where
  pairs : Fin colors → Finset (Fin k) → L → Set (D.M × D.N)
  left : ∀ c H v, D.left.read c H v = Prod.fst '' pairs c H v
  right : ∀ c H v, D.right.read c H v = Prod.snd '' pairs c H v

variable {D} {t : Table k L} {c : Fin colors} {B : Set (Fin k)}
    (J : Joint D) (W : Divided D t c B)

def reduced : Flags W :=
  fun H l => {z | ∃ (u : P D t c B) (v : Q D t c B),
    (u.val,v.val) ∈ J.pairs c H l ∧ z = (W.X.r u,W.y.val v)}

def project : Projections W where
  read := reduced J W
  primal := by
    intro H sub l hl u hu
    rw [J.left] at hu
    obtain ⟨⟨m,n⟩,mem,e⟩ := hu
    change m = u.val at e
    subst m
    have hn : n ∈ D.right.read c H l := by
      rw [J.right]
      exact ⟨_,mem,rfl⟩
    have inQ : n ∈ Q D t c B := (le_sup_left :
        Submodule.span D.R (values D.right t c B) ≤ Q D t c B)
      (Submodule.subset_span (R := D.R) (s := values D.right t c B) ⟨H,sub,l,hl,hn⟩)
    exact ⟨_,u,⟨n,inQ⟩,mem,rfl⟩
  dual := by
    intro H sub l hl v hv
    rw [J.right] at hv
    obtain ⟨⟨m,n⟩,mem,e⟩ := hv
    change n = v.val at e
    subst n
    have hm : m ∈ D.left.read c H l := by
      rw [J.left]
      exact ⟨_,mem,rfl⟩
    have inP : m ∈ P D t c B := (le_sup_left :
        Submodule.span D.R (values D.left t c B) ≤ P D t c B)
      (Submodule.subset_span (R := D.R) (s := values D.left t c B) ⟨H,sub,l,hl,hm⟩)
    exact ⟨_,⟨m,inP⟩,v,mem,rfl⟩

end MRChecks.PairFlags
