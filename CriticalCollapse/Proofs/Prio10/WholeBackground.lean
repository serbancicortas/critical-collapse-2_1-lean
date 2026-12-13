module

public import CriticalCollapse.Proofs.MiscBGB.BackgroundSlopeTransfer
public import CriticalCollapse.Proofs.MiscBGB.BackgroundClosedChart
public import CriticalCollapse.Proofs.Prio10.Endpoint
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section

namespace CriticalCollapse.Prio10
open Set B0 Elem Rrx294 MiscBGB

/-- BD-DEC (P65-BONDI-DIFFS L.97–102), full background chart.
The selected physical background extends through zero with positive radial
Jacobian. The original Region I fields and the Region II extension remain
identified on the entire negative chart. -/
theorem bd_background_whole_chart (n : ℕ) (hn : 4 ≤ n) (Lambda : ℝ)
    (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ uIn ∈ Ico (-U) 0,
      ∃ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (b0P n uIn 0) O r phi ∧
      EqOn O (bgCommonLapse hn hLambda uIn) (toUV n '' b0D uIn) ∧
      EqOn r (bgCommonRadius hn hLambda uIn) (toUV n '' b0D uIn) ∧
      EqOn phi (bgCommonScalar hn hLambda uIn) (toUV n '' b0D uIn) ∧
      ∀ p ∈ b0P n uIn 0, 0 < partialV (b0P n uIn 0) r p := by
  obtain ⟨UC,hUC,hUC1,hUCS,HC⟩ := bgCommon_closed_chart_solution hn hLambda
  obtain ⟨UR,hUR,_,_,HR⟩ := bgCommon_radial_positive hn hLambda
  let U := min UC UR
  have hUC' : U ≤ UC := min_le_left _ _
  have hUR' : U ≤ UR := min_le_right _ _
  refine ⟨U,lt_min hUC hUR,hUC'.trans hUC1,?_⟩
  intro uIn hu
  have smaller {Q : ℝ} (hQ : U ≤ Q) : uIn ∈ Ico (-Q) 0 :=
    ⟨(neg_le_neg hQ).trans hu.1,hu.2⟩
  obtain ⟨O,r,phi,hSol,hO,hr,hphi⟩ := HC uIn (smaller hUC')
  have hSrc := smaller (hUC'.trans hUCS)
  let D := toUV n '' b0D uIn
  let P := b0P n uIn 0
  have hn1 : 1 ≤ n := by omega
  have hD := toUV_image_b0D hn1 uIn
  have hsub : D ⊆ P := by
    change toUV n '' b0D uIn ⊆ P
    rw [hD]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have hNeg := bgSource_common_chart_solution hn hLambda uIn hSrc 3 (by norm_num)
  have hEqV : EqOn (partialV P r) (partialV D (bgCommonRadius hn hLambda uIn)) D := by
    intro p hp
    exact (Model2.partialV_subset hsub hNeg.2.1 hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (Calc.partialV_congr hr hp)
  refine ⟨O,r,phi,hSol,hO,hr,hphi,?_⟩
  intro p hp
  change p ∈ P at hp
  rcases hp.2.2.2.lt_or_eq with hpNeg | hpZero
  · have hpD : p ∈ D := by
      change p ∈ toUV n '' b0D uIn
      rw [hD]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hpNeg⟩
    exact (hEqV hpD).symm ▸ HR uIn (smaller hUR') p hpD
  · let u := p.1
    have hu0 : u < 0 := hp.2.1
    have hVC := b0Vchart_neg (n := n) (b0vC_neg n hLambda hu0)
    have hI : ∀ x ∈ Icc (b0VC n Lambda u) 0, (u,x) ∈ P := by
      intro x hx
      rcases hx.2.lt_or_eq with hxNeg | rfl
      · have hII : (u,x) ∈ toUV n '' B0.regionII n Lambda uIn :=
          (reg41_region_iff hn1 hLambda).2 ⟨hp.1,hu0,hx.1,hxNeg⟩
        exact hsub (image_mono (bgSource_regionII_subset hn hLambda uIn hSrc) hII)
      · exact ⟨hp.1,hu0,(b0Vchart_neg hu0).le,le_rfl⟩
    let L := (bgSourceCoefficient hn hLambda)⁻¹ * |u|^(b0c n^2+2)
    have hL : 0 < L := mul_pos (inv_pos.mpr (bgSourceCoefficient_pos hn hLambda))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _)
    have hLower : ∀ x ∈ Ico (b0VC n Lambda u) 0, L ≤ partialV P r (u,x) := by
      intro x hx
      have hII : (u,x) ∈ toUV n '' B0.regionII n Lambda uIn :=
        (reg41_region_iff hn1 hLambda).2 ⟨hp.1,hu0,hx.1,hx.2⟩
      have hpD : (u,x) ∈ D := image_mono (bgSource_regionII_subset hn hLambda uIn hSrc) hII
      have hrow := ((bgSource_spec hn hLambda uIn hSrc).2.1.2.2.2.2.2.1 _ hII).2.2.1
      rw [hEqV hpD,(bgCommon_regionII_partials hn hLambda uIn hSrc _ hII).2.1]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Real.rpow_nonneg (abs_nonneg x) (2*(n:ℝ)-1)))
        (inv_nonneg.mpr (bgSourceCoefficient_pos hn hLambda).le)).trans hrow
    rw [show p = (u,0) from Prod.ext rfl hpZero]
    exact positive_on_closed_slice hVC hL hSol.2.1
      (hSol.2.2.2.1.of_le (by norm_num)) hI hLower 0 ⟨hVC.le,le_rfl⟩

/-- BD-DEC, BD-NPHI and BD-GBAR (P65-BONDI-DIFFS L.97–102, L.156–200).
The complete background strip lies in the closed chart of the same
physical background, from its actual epsilon seam through V=0. Its
incoming interval is nondegenerate and lies within the chosen cone cutoff. -/
theorem bd_whole_strip_geometry (n : ℕ) (hn : 4 ≤ n) (Lambda : ℝ)
    (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ, 0 < eps → eps ≤ e → eps < eps1 uIn →
      uIn < uEps eps ∧ epsilonVSeam n (b0c n) Lambda eps < 0 ∧
      (∀ u ∈ Icc uIn (uEps eps), u < 0 ∧ |uEps eps| ≤ |u| ∧ |u| ≤ |uIn|) ∧
      Icc uIn (uEps eps) ×ˢ Icc (epsilonVSeam n (b0c n) Lambda eps) 0 ⊆ b0P n uIn 0 := by
  obtain ⟨US,hUS,e,he,he16,HS⟩ := RrChainD.strip2G_sourceSeamBetween n hn hLambda
  let U := min (1/2) US
  have hUhalf : U ≤ 1/2 := min_le_left _ _
  refine ⟨U,lt_min (by norm_num) hUS,hUhalf,e,he,he16,?_⟩
  intro uIn huIn eps hε hεe hε1
  have hCone : -1 < uIn := by linarith only [huIn.1,hUhalf]
  have hT := (bn01_between_iff huIn.2 hCone hε).mpr hε1
  have hIn : |uIn| ≤ US := by
    rw [abs_of_neg huIn.2]
    exact (neg_le.mp huIn.1).trans (min_le_right _ _)
  obtain ⟨_,hSeam,hC,hLower,_⟩ := HS uIn huIn.2 hIn eps hε hεe hT.1
  have hV : epsilonVSeam n (b0c n) Lambda eps < 0 :=
    b0Vchart_neg (hSeam.trans hC)
  refine ⟨hT.1,hV,?_,?_⟩
  · intro u hu
    have hu0 := hu.2.trans_lt hT.2
    exact ⟨hu0,by rw [abs_of_neg hT.2,abs_of_neg hu0]; exact neg_le_neg hu.2,
      by rw [abs_of_neg hu0,abs_of_neg huIn.2]; exact neg_le_neg hu.1⟩
  · intro p hp
    have hp0 := hp.1.2.trans_lt hT.2
    have hGamma : b0VGamma n p.1 ≤ b0VGamma n (uEps eps) :=
      (b0Vchart_le_iff (by omega : 1 ≤ n) hp0 hT.2).2 hp.1.2
    exact ⟨hp.1.1,hp0,(hGamma.trans hLower.le).trans hp.2.1,hp.2.2⟩

end CriticalCollapse.Prio10
