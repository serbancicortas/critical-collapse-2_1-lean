module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripVerticalGeometry
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 NCData

/-- O2-BOOT (RR-O2 §6.3), first contact on a closed strip between an
increasing matching graph and a fixed outgoing coordinate. The strips
cut out by the height above the matching graph contain the characteristic
past of each of their points. Compactness gives a first contact if the
unit threshold is ever reached. -/
theorem firstStrip_bootstrap_first_contact
    {uIn uEnd VEnd : ℝ} {curve : ℝ → ℝ} (hcurve : Continuous curve)
    (hmono : MonotoneOn curve (Icc uIn uEnd))
    {F : ℝ × ℝ → ℝ} :
    let S := {p : ℝ × ℝ | p.1 ∈ Icc uIn uEnd ∧ curve p.1 ≤ p.2 ∧ p.2 ≤ VEnd}
    ContinuousOn F S →
    (∀ p ∈ S, p.2 = curve p.1 → F p < 1) →
    (∀ p ∈ S,
      (∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → F q ≤ 1) → F p < 1) →
    ∀ p ∈ S, F p < 1 := by
  intro S hF hinit himprove
  let height : ℝ × ℝ → ℝ := fun p => p.2 - curve p.1
  have hheight : Continuous height := continuous_snd.sub (hcurve.comp continuous_fst)
  have hclosed : IsClosed S := by
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hcurve.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hcompact : IsCompact S := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed
    intro p hp
    exact ⟨hp.1,(hmono ⟨le_rfl,hp.1.1.trans hp.1.2⟩ hp.1 hp.1.1).trans hp.2.1,hp.2.2⟩
  let B := S ∩ F ⁻¹' Ici 1
  have hB : IsCompact B :=
    hF.upperSemicontinuousOn.isCompact_inter_preimage_Ici hcompact 1
  suffices hnone : ¬ B.Nonempty by
    intro p hp
    exact lt_of_not_ge (fun hbad => hnone ⟨p,hp,hbad⟩)
  intro hbad
  obtain ⟨p,hp,hmin⟩ := hB.exists_isMinOn hbad hheight.continuousOn
  have hweak : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → F q ≤ 1 := by
    intro q hq hu hV
    by_contra! hqbad
    have hsegment : MapsTo (fun t : ℝ => (q.1,t)) (Icc (curve q.1) q.2) S :=
      fun _ ht => ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
    have hstart : F (q.1,curve q.1) < 1 :=
      hinit _ (hsegment ⟨le_rfl,hq.2.1⟩) rfl
    obtain ⟨t,ht,hval⟩ := intermediate_value_Icc hq.2.1
      (hF.comp (continuous_const.prodMk continuous_id).continuousOn hsegment)
      (show (1 : ℝ) ∈ Icc (F (q.1,curve q.1)) (F q) from ⟨hstart.le,hqbad.le⟩)
    have htlt : t < q.2 := lt_of_le_of_ne ht.2 (fun heq => by
      subst t
      exact (ne_of_gt hqbad) hval)
    have hmin' : p.2 - curve p.1 ≤ t - curve q.1 :=
      hmin (show (q.1,t) ∈ B from ⟨hsegment ht,hval.ge⟩)
    have hcurve' := hmono hp.1.1 hq.1 hu
    linarith
  exact (not_lt_of_ge hp.2) (himprove p hp.1 hweak)

/-- O2-BOOT (RR-O2 §6.3), the actual common-chart strip is admissible for
the first-contact argument, including its two characteristic endpoints. -/
theorem firstStrip_source_bootstrap_first_contact {n : ℕ} (hn : 1 ≤ n)
    {c Lambda eps uIn : ℝ} (hLambda : Lambda < 0) (he : 0 < eps)
    (hce : cEps c eps ≠ 0) {F : ℝ × ℝ → ℝ} :
    let S := firstStripCommonDomain n c Lambda eps uIn
    let VC := fun u => b0Vchart n (vCurveEps c Lambda eps u)
    ContinuousOn F S →
    (∀ p ∈ S, p.2 = VC p.1 → F p < 1) →
    (∀ p ∈ S,
      (∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → F q ≤ 1) → F p < 1) →
    ∀ p ∈ S, F p < 1 := by
  intro S VC hF hinit himprove
  have hS : S = {p : ℝ × ℝ | p.1 ∈ Icc uIn (Elem.uEps eps) ∧
      VC p.1 ≤ p.2 ∧ p.2 ≤ VC (Elem.uEps eps)} :=
    Set.ext (firstStripCommonDomain_iff hn hLambda he hce)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : 0 < curveCoeffEps c Lambda eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  have hcv : Continuous (vCurveEps c Lambda eps) := by
    rw [funext (epsilon_curve_monomial hce)]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (by positivity)))).neg
  have hVC : Continuous VC :=
    ((continuous_abs.rpow_const (fun _ => Or.inr (by positivity :
      0 ≤ 1 / (2 * (n : ℝ))))).neg).comp hcv
  have hmono : MonotoneOn VC (Icc uIn (Elem.uEps eps)) := by
    intro u hu v hv huv
    have he0 := Elem.uEps_neg he
    have hu0 := hu.2.trans_lt he0
    have hv0 := hv.2.trans_lt he0
    apply (b0Vchart_le_iff hn (vCurveEps_neg c Lambda eps u hLambda hce hu0)
      (vCurveEps_neg c Lambda eps v hLambda hce hv0)).2
    rw [epsilon_curve_monomial hce,epsilon_curve_monomial hce,abs_of_neg hu0,abs_of_neg hv0]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (neg_nonneg.mpr hv0.le) (neg_le_neg huv) (by positivity)) hk.le)
  rw [hS] at hF hinit himprove ⊢
  exact firstStrip_bootstrap_first_contact hVC hmono hF hinit himprove

end CriticalCollapse.MiscBGB
