module

public import CriticalCollapse.Proofs.BpChainC.BootstrapSet
public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology MeasureTheory

/-- BP-PERT#openness-closedness-existence,:
the actual variable-endpoint scalar energy is continuous on a closed
rectangle whenever its scalar trace is continuous there. -/
theorem bpPert_energy_continuousOn {a b vBig : ℝ} {theta : ℝ × ℝ → ℝ}
    (ht : ContinuousOn theta (Icc a b ×ˢ Icc 0 vBig)) :
    ContinuousOn (fun q : ℝ × ℝ => ∫ t in (0 : ℝ)..q.2, |theta (q.1,t)|^2)
      (Icc a b ×ˢ Icc 0 vBig) := by
  let S := Icc a b ×ˢ Icc 0 vBig
  let F : C(S,ℝ) := ⟨fun q => theta q,ht.domRestrict⟩
  obtain ⟨H,hH⟩ := F.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
  have he : ∀ q ∈ S, H q = theta q := by
    intro q hq
    exact congrArg (fun G : C(S,ℝ) => G ⟨q,hq⟩) hH
  have hcont : Continuous (fun q : ℝ × ℝ => ∫ t in (0 : ℝ)..q.2, |H (q.1,t)|^2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q t => |H (q.1,t)|^2) (by fun_prop) continuous_snd
  apply hcont.continuousOn.congr
  intro q hq
  apply intervalIntegral.integral_congr
  intro t ht'
  rw [uIcc_of_le hq.2.1] at ht'
  dsimp only
  rw [he (q.1,t) ⟨hq.1,ht'.1,ht'.2.trans hq.2.2⟩]

/-- BP-PERT#openness-closedness-existence, L.641-649: the actual four
bootstrap gaps have a uniform height extension. The source improvements
1 versus 10, 2 versus 100 and 10 versus 100 give strict gaps at every
point of the compact top edge. Continuity is needed only on its collar. -/
theorem bpPert_strict_gaps_extend {p : ℕ} {a b w wBig lam : ℝ}
    {dv gamma energy : ℝ × ℝ → ℝ} {coneB coneGamma : ℝ → ℝ}
    (hb : b < 0) (hw : 0 < w) (hwBig : w < wBig) (hlam : lam ≠ 0)
    (hdv : ContinuousOn dv (Icc a b ×ˢ Icc w wBig))
    (hg : ContinuousOn gamma (Icc a b ×ˢ Icc w wBig))
    (hE : ContinuousOn energy (Icc a b ×ˢ Icc w wBig))
    (hbc : ContinuousOn coneB (Icc a b)) (hgc : ContinuousOn coneGamma (Icc a b))
    (hg0 : ∀ u ∈ Icc a b, 0 < coneGamma u)
    (htop : ∀ u ∈ Icc a b,
      0 < dv (u,w) ∧ dv (u,w) ≤ Real.exp (-coneB u) ∧
      |gamma (u,w)-coneGamma u| ≤
        2*Real.exp (-coneB u)*w^(1/4 : ℝ)*|u| * (coneGamma u)^2 ∧
      energy (u,w) ≤ 10*lam^2*w^(2*p+1)*Real.exp (2*coneB u)) :
    ∃ w' ∈ Ioc w wBig, ∀ q ∈ Icc a b ×ˢ Icc w w',
      0 < dv q ∧ dv q ≤ 10*Real.exp (-coneB q.1) ∧
      |gamma q-coneGamma q.1| ≤
        100*Real.exp (-coneB q.1)*q.2^(1/4 : ℝ)*|q.1| * (coneGamma q.1)^2 ∧
      energy q ≤ 100*lam^2*q.2^(2*p+1)*Real.exp (2*coneB q.1) := by
  let S := Icc a b ×ˢ Icc w wBig
  let f : Fin 4 → ℝ × ℝ → ℝ := ![fun q => -dv q,dv,
    fun q => |gamma q-coneGamma q.1|,energy]
  let g : Fin 4 → ℝ × ℝ → ℝ := ![fun _ => 0,
    fun q => 10*Real.exp (-coneB q.1),
    fun q => 100*Real.exp (-coneB q.1)*q.2^(1/4 : ℝ)*|q.1| * (coneGamma q.1)^2,
    fun q => 100*lam^2*q.2^(2*p+1)*Real.exp (2*coneB q.1)]
  have hbcS : ContinuousOn (fun q : ℝ × ℝ => coneB q.1) S :=
    hbc.comp continuous_fst.continuousOn (fun _ hq => hq.1)
  have hgcS : ContinuousOn (fun q : ℝ × ℝ => coneGamma q.1) S :=
    hgc.comp continuous_fst.continuousOn (fun _ hq => hq.1)
  have hf : ∀ i, ContinuousOn (f i) S := by
    intro i
    fin_cases i <;> simp only [f,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    · exact hdv.neg
    · exact hdv
    · exact (hg.sub hgcS).abs
    · exact hE
  have hg' : ∀ i, ContinuousOn (g i) S := by
    intro i
    fin_cases i <;> simp only [g,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    · exact continuousOn_const
    · exact continuousOn_const.mul hbcS.neg.rexp
    · have hp : ContinuousOn (fun q : ℝ × ℝ => q.2^(1/4 : ℝ)) S :=
        continuous_snd.continuousOn.rpow_const (fun q hq => Or.inl (ne_of_gt (hw.trans_le hq.2.1)))
      exact (((continuousOn_const.mul hbcS.neg.rexp).mul hp).mul continuous_fst.abs.continuousOn).mul (hgcS.pow 2)
    · exact ((continuousOn_const.mul (continuous_snd.continuousOn.pow (2*p+1))).mul
        (continuousOn_const.mul hbcS).rexp)
  have hgap : ∀ i, ∀ u ∈ Icc a b, f i (u,w) < g i (u,w) := by
    intro i u hu
    have hh := htop u hu
    have hpos : 0 < Real.exp (-coneB u)*w^(1/4 : ℝ)*|u| * (coneGamma u)^2 := by
      exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hw _))
        (abs_pos.mpr (hu.2.trans_lt hb).ne)) (sq_pos_of_pos (hg0 u hu))
    have hposE : 0 < lam^2*w^(2*p+1)*Real.exp (2*coneB u) := by positivity
    fin_cases i <;> simp only [f,g,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    · change -dv (u,w) < 0
      linarith [hh.1]
    · change dv (u,w) < 10*Real.exp (-coneB u)
      linarith [hh.2.1,Real.exp_pos (-coneB u)]
    · change |gamma (u,w)-coneGamma u| < 100*Real.exp (-coneB u)*w^(1/4 : ℝ)*|u| * (coneGamma u)^2
      nlinarith only [hh.2.2.1,hpos]
    · change energy (u,w) < 100*lam^2*w^(2*p+1)*Real.exp (2*coneB u)
      nlinarith only [hh.2.2.2,hposE]
  obtain ⟨w',hw',hext⟩ := bpPert_finite_gap_extension_on hwBig f g hf hg' hgap
  refine ⟨w',hw',?_⟩
  intro q hq
  have h0 := hext q hq 0
  have h1 := hext q hq 1
  have h2 := hext q hq 2
  have h3 := hext q hq 3
  simp only [f,g,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at h0 h1 h2 h3
  change -dv q < 0 at h0
  exact ⟨by linarith,h1.le,h2.le,h3.le⟩

end CriticalCollapse.BpChainC
