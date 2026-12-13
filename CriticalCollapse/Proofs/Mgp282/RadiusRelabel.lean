module

public import CriticalCollapse.Proofs.Mgp282.LabelInverse
public import CriticalCollapse.Proofs.Mgp282.FlowCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- MASS-GAP L628: replacing an incoming v label by its initial radius f(v). -/
def radiusRelabelMap (f : ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,f p.2)

/-- MASS-GAP L628: the inverse initial-radius relabelling on a fixed
closed interval of incoming labels. -/
noncomputable def radiusRelabelInverse (f : ℝ → ℝ) (I : Set ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p => (p.1,Function.invFunOn f I p.2)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): initial-radius
relabelling and its inverse are C² on the source flow domain. -/
lemma radiusRelabel_regular {c d : ℝ} {f f' : ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc c d))
    (hd : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hp : ∀ x ∈ Icc c d, 0 < f' x) (hV : MapsTo Prod.snd V (Icc c d)) :
    let W := radiusRelabelMap f '' V
    BijOn (radiusRelabelMap f) V W ∧
    LeftInvOn (radiusRelabelInverse f (Icc c d)) (radiusRelabelMap f) V ∧
    MapsTo (radiusRelabelInverse f (Icc c d)) W V ∧
    ContDiffOn ℝ 2 (radiusRelabelMap f) V ∧
    ContDiffOn ℝ 2 (radiusRelabelInverse f (Icc c d)) W := by
  dsimp only
  obtain ⟨hm,hgi,-⟩ := radiusLabel_inverse hcd hf hd hp
  have hl : LeftInvOn (radiusRelabelInverse f (Icc c d)) (radiusRelabelMap f) V := by
    intro p hp
    exact Prod.ext rfl (hm.injOn.leftInvOn_invFunOn (hV hp))
  have hb : BijOn (radiusRelabelMap f) V (radiusRelabelMap f '' V) := by
    refine ⟨mapsTo_image _ _,?_,surjOn_image _ _⟩
    intro p hp q hq he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change p.1 = q.1 at h1
    change f p.2 = f q.2 at h2
    exact Prod.ext h1 (hm.injOn (hV hp) (hV hq) h2)
  refine ⟨hb,hl,?_,contDiffOn_fst.prodMk (hf.comp contDiffOn_snd hV),?_⟩
  · rintro q ⟨p,hp,rfl⟩
    rw [hl hp]
    exact hp
  · apply contDiffOn_fst.prodMk (hgi.comp contDiffOn_snd ?_)
    rintro q ⟨p,hp,rfl⟩
    exact mem_image_of_mem _ (hV hp)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): initial-radius
relabelling preserves unique within-domain derivatives. -/
lemma radiusRelabel_uniqueDiffOn {c d : ℝ} {f f' : ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hV : UniqueDiffOn ℝ V) (hm : MapsTo Prod.snd V (Icc c d))
    (hd : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hp : ∀ x ∈ Icc c d, 0 < f' x) :
    UniqueDiffOn ℝ (radiusRelabelMap f '' V) := by
  let A := fun p : ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (f' p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hT : ∀ p ∈ V, HasFDerivWithinAt (radiusRelabelMap f) (A p) V p := by
    intro p hp
    exact (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := V)).prodMk
      ((hd p.2 (hm hp)).comp_hasFDerivWithinAt p
        (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := p) (s := V)) hm)
  apply hV.image hT
  intro p hpV
  apply Function.Surjective.denseRange
  rintro ⟨x,y⟩
  refine ⟨(x,y / f' p.2),?_⟩
  apply Prod.ext
  · rfl
  · change f' p.2 * (y / f' p.2) = y
    exact mul_div_cancel₀ y (hp p.2 (hm hpV)).ne'

end CriticalCollapse.Mgp282
