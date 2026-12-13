module

public import CriticalCollapse.Proofs.RiEps.BondiFieldBridge

@[expose] public section
namespace CriticalCollapse.RiEps
open Set

/-- Graph nodes RIE-BC3/RIE-BCU/RIE-DU (RIEPS-CLOSE §5.2 §4): the closed strip between a continuous graph
strictly above the diagonal and the diagonal is the closure of its
interior, including its corners. This supplies the domain condition for
finite mixed-partial commutations. -/
theorem graphStrip_subset_closure_interior {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : Continuous h) (hwidth : ∀ u ∈ Icc a b, u < h u) :
    {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ p.2 ∧ p.2 ≤ h p.1} ⊆
      closure (interior {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ p.2 ∧ p.2 ≤ h p.1}) := by
  let D : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ p.2 ∧ p.2 ≤ h p.1}
  let S : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 < b ∧ p.1 < p.2 ∧ p.2 < h p.1}
  let T : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo 0 1
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, (1-q.2)*q.1+q.2*h q.1)
  have hF : Continuous F := by
    exact continuous_fst.prodMk
      (((continuous_const.sub continuous_snd).mul continuous_fst).add
        (continuous_snd.mul (hh.comp continuous_fst)))
  have hSopen : IsOpen S := by
    convert ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd (hh.comp continuous_fst))) using 1
    ext p
    simp only [S, mem_ofPred_eq, mem_inter_iff, Function.comp_apply]
    tauto
  have hSD : S ⊆ D := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  have hFi : F '' T ⊆ interior D := by
    apply subset_trans _ (interior_maximal hSD hSopen)
    rintro _ ⟨⟨u,t⟩, ⟨hu,ht⟩, rfl⟩
    have hw := hwidth u ⟨hu.1.le,hu.2.le⟩
    change a < u ∧ u < b ∧ u < (1-t)*u+t*h u ∧ (1-t)*u+t*h u < h u
    refine ⟨hu.1,hu.2,?_,?_⟩
    · nlinarith only [mul_pos ht.1 (sub_pos.mpr hw)]
    · nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hw)]
  intro p hp
  have hw := sub_pos.mpr (hwidth p.1 ⟨hp.1,hp.2.1⟩)
  let t := (p.2-p.1)/(h p.1-p.1)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hp.2.2.1) hw.le
    · exact (div_le_one hw).2 (by linarith only [hp.2.2.2])
  have hq : (p.1,t) ∈ closure T := by
    dsimp only [T]
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨⟨hp.1,hp.2.1⟩,ht⟩
  have hpF : F (p.1,t) = p := by
    apply Prod.ext
    · rfl
    · dsimp only [F,t]
      field_simp [hw.ne']
      ring
  have hm : p ∈ F '' closure T := ⟨(p.1,t), hq, hpF⟩
  exact closure_mono hFi (image_closure_subset_closure_image hF hm)

/-- Graph nodes RIE-BC3/RIE-BCU/RIE-DU (actual domain of RIEPS-CLOSE
§5): strict curve ordering and the nondegenerate source u interval imply
the closure-of-interior condition on the actual epsilon region. -/
theorem epsilonRegion_subset_closure_interior {uIn uE c Lambda eps : ℝ}
    (hu : uIn < uE)
    (hwidth : ∀ u ∈ Icc uIn uE, u < NCData.vCurveEps c Lambda eps u) :
    NCData.regionIEps uIn uE c Lambda eps ⊆
      closure (interior (NCData.regionIEps uIn uE c Lambda eps)) := by
  have hq : 0 ≤ 1 + NCData.alphaEps c eps / (NCData.cEps c eps)^(2 : ℕ) := by
    unfold NCData.alphaEps
    positivity
  have hc : Continuous (NCData.vCurveEps c Lambda eps) := by
    unfold NCData.vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hq))
  exact graphStrip_subset_closure_interior hu hc hwidth

end CriticalCollapse.RiEps
