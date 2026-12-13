module

public import CriticalCollapse.Proofs.Prio7.IntrinsicWeights
public import CriticalCollapse.Proofs.RrChainB.SourceGamma

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211

/-- Graph node RR-63-E (RIEPS-CLOSE section 4.2, G1): two-sided
background gamma comparison gives the complete logarithmic size bound,
including the fixed normalization by two. -/
theorem rr63E_logSizeOfComparison {g C X s : ℝ}
    (hC : 1 ≤ C) (hX : 1 ≤ X) (hs : s ∈ Icc (0 : ℝ) 1)
    (hlo : C⁻¹*X^s ≤ g) (hhi : g ≤ C*X^s) :
    0 < g ∧ |Real.log (g/2)| ≤ (1+Real.log C+Real.log 2)*(1+Real.log X) := by
  have hCp : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hpow : 0 < X^s := Real.rpow_pos_of_pos hXp _
  have hgp : 0 < g := (mul_pos (inv_pos.mpr hCp) hpow).trans_le hlo
  have hlow := Real.log_le_log (mul_pos (inv_pos.mpr hCp) hpow) hlo
  have hhigh := Real.log_le_log hgp hhi
  rw [Real.log_mul (inv_pos.mpr hCp).ne' hpow.ne',Real.log_inv,
    Real.log_rpow hXp] at hlow
  rw [Real.log_mul hCp.ne' hpow.ne',Real.log_rpow hXp] at hhigh
  have hxlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hclog : 0 ≤ Real.log C := Real.log_nonneg hC
  have h2log : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : |Real.log g| ≤ Real.log C+Real.log X := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hlow,hhigh,mul_nonneg hs.1 hxlog,
      mul_le_mul_of_nonneg_right hs.2 hxlog]
  refine ⟨hgp,?_⟩
  rw [Real.log_div hgp.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    _ ≤ |Real.log g|+|Real.log 2| := abs_sub _ _
    _ ≤ Real.log C+Real.log X+Real.log 2 := by rw [abs_of_nonneg h2log]; gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg (add_nonneg hclog h2log) hxlog]

/-- Graph node RR-63-E (RIEPS-CLOSE section 4.2, G1–G2): all
background gamma suppliers follow from the landed uniform Region I
estimates and intrinsic radius weight on the actual enlarged region.
The coefficient and cutoff precede the cone and all solution fields. -/
theorem rr63E_backgroundGammaBounds {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ B ≥ 1, ∃ U > 0, U ≤ 1 ∧
    ∀ c uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
    ∀ O r phi : ℝ × ℝ → ℝ,
    let D := regionK (c^2) (curveCoeffEps c L 0/4) uIn
    IsDoubleNullSolution 3 L D O r phi →
    HasCenterData D (phiCenterLog c) O r phi →
    let g := fun q => O q/partialV D r q
    ContDiffOn ℝ 3 g D ∧ (∀ p ∈ D, 0 < g p) ∧
    ∀ p ∈ D,
      |g p| ≤ B*|p.1/p.2|^(c^2) ∧
      |Real.log (g p/2)| ≤ B*(1+Real.log |p.1/p.2|) ∧
      |partialV D (fun q => Real.log (g q)) p| ≤ B/|p.2| := by
  obtain ⟨C0,hC0,C,hC,UC,hUC,hUC1,HC⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UI,hUI,hUI1,HI⟩ := Prio7.rr63Dc2_intrinsicBackgroundWeights hn hL
  let U := min UC UI
  let A := max 1 C
  let B := A+(1+Real.log A+Real.log 2)+5*C
  have hA1 : 1 ≤ A := le_max_left _ _
  have hCA : C ≤ A := le_max_right _ _
  have hAp : 0 < A := lt_of_lt_of_le (by norm_num) hA1
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hA1,hlogA,hlog2,hC]
  have hAB : A ≤ B := by dsimp [B]; linarith only [hlogA,hlog2,hC]
  have hLB : 1+Real.log A+Real.log 2 ≤ B := by dsimp [B]; linarith only [hA1,hC]
  have h5B : 5*C ≤ B := by dsimp [B]; linarith only [hA1,hlogA,hlog2]
  refine ⟨B,hB1,U,lt_min hUC hUI,(min_le_left _ _).trans hUC1,?_⟩
  intro c uIn hc hu hcut O r phi D hs hd g
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  obtain ⟨hg,hlogg,hgpos⟩ := rr63E_backgroundGammaRegularity hK hL.le hs hd
  refine ⟨hg,hgpos,?_⟩
  have hs2 : IsDoubleNullSolution 2 L D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have H := HC c (curveCoeffEps c L 0/4) uIn
    (rr63Dc2I2_backgroundParameter hn hc) hu (hcut.trans (min_le_left _ _)) O r phi hs2 hd
  intro p hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hgl,hgu⟩ := H.1 p hp
  have hj := H.2.2.1.2.1 p hp
  have hlo := hj.2.2.1
  have hrvv := hj.2.2.2.2
  have hrv : 1/4 ≤ partialV D r p := ((H.2.2.1.1 p hp).1).1
  have hrvp : 0 < partialV D r p := by linarith only [hrv]
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg hp.2.1,abs_of_neg hv]
    linarith only [hp.2.2.1]
  have hxlog : 0 ≤ Real.log |p.1/p.2| := Real.log_nonneg hX
  have hXp : 0 < |p.1/p.2| := lt_of_lt_of_le (by norm_num) hX
  have hpow : 0 ≤ |p.1/p.2|^(c^2) := Real.rpow_nonneg (abs_nonneg _) _
  rw [← abs_div] at hgl hgu hrvv
  have hlow : A⁻¹*|p.1/p.2|^(c^2) ≤ g p := by
    apply le_trans _ hgl
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hAp hC).mpr hCA) hpow
  have hhigh : g p ≤ A*|p.1/p.2|^(c^2) := hgu.trans (by gcongr)
  have hlog := (rr63E_logSizeOfComparison hA1 hX ⟨(sq_nonneg c),hcR.2.le⟩ hlow hhigh).2
  have hr : 0 ≤ r p := (hd.1 p hp).1
  have hsmall := (HI c uIn hc hu (hcut.trans (min_le_right _ _)) O r phi hs hd p hp).2
  have hweight : r p*|p.1/p.2|^(c^2+1) ≤ |p.2|⁻¹ := by
    rw [Real.rpow_add hXp,Real.rpow_one,abs_div]
    calc
      _ = (r p*|p.1| *(|p.1|/|p.2|)^(c^2))*|p.2|⁻¹ := by ring
      _ ≤ 1*|p.2|⁻¹ := mul_le_mul_of_nonneg_right (by simpa only [abs_div] using hsmall)
        (inv_nonneg.mpr hV.le)
      _ = _ := one_mul _
  have hratio : |partialV D (partialV D r) p/partialV D r p| ≤ 4*C/|p.2| := by
    rw [abs_div,abs_of_pos hrvp]
    have hi : (partialV D r p)⁻¹ ≤ 4 := by
      rw [← one_div,div_le_iff₀ hrvp]; linarith only [hrv]
    calc
      _ = |partialV D (partialV D r) p| *(partialV D r p)⁻¹ := by ring
      _ ≤ (C*r p*|p.1/p.2|^(c^2+1))*4 := by gcongr
      _ = 4*C*(r p*|p.1/p.2|^(c^2+1)) := by ring
      _ ≤ 4*C*|p.2|⁻¹ := mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by ring
  have hlogid := rrF1D_coefficient hs hp hrvp.ne'
  have hlogv : |partialV D (fun q => Real.log (g q)) p| ≤ 5*C/|p.2| := by
    have heq : partialV D (fun q => Real.log (g q)) p =
        partialV D (fun q => Real.log (O q)) p-
          partialV D (partialV D r) p/partialV D r p := by linarith only [hlogid]
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add hlo hratio).trans (by ring_nf; rfl))
  refine ⟨?_,hlog.trans ?_,hlogv.trans ?_⟩
  · rw [abs_of_pos (hgpos p hp)]
    exact hhigh.trans (by gcongr)
  · gcongr
  · gcongr

end CriticalCollapse.RrChainB
