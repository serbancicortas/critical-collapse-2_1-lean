module

public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section
namespace CriticalCollapse.B05274
open Set GtCt14 Loc4b CtxHol GtCore148

/-- Graph node BNC09-05: after scalar order three is
controlled, the lapse source has two uniformly bounded derivatives. The
constant is chosen before the domain and fields, from lower lapse size and
the scalar bound alone; no radius gap enters. -/
theorem bnc0905_metric_source_uniform (Λ B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
      ∀ ω φ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 ω D → ContDiffOn ℝ 3 φ D →
      JetDist 2 D ω (fun _ => 0) B → JetDist 3 D φ (fun _ => 0) T →
      (∀ p ∈ D, Real.exp (ω p) ≤ B) →
      JetDist 2 D (omegaForcing Λ D (fun p => Real.exp (ω p)) φ) (fun _ => 0) K := by
  obtain ⟨Be,hBe,he⟩ := gt22_expJets_uniform 2 B B hB hB
  refine ⟨4*T*T+|Λ/2| *Be,by positivity,?_⟩
  intro D hD ω φ cw cp bw bp hExp
  have cU := pd_contDiffOn hD cp true
  have cV := pd_contDiffOn hD cp false
  have hm := jetBound_mul hD hT hT cU cV (bp.pd_zero true) (bp.pd_zero false)
  have hmn := jetDist_neg hD (cU.mul cV) contDiffOn_const hm
  have heΛ := jetDist_const_mul hD cw.exp contDiffOn_const (he D hD ω cw bw hExp) (Λ/2)
  have hh := jetDist_add hD (cU.mul cV).neg contDiffOn_const
    (contDiffOn_const.mul cw.exp) contDiffOn_const hmn heΛ
  norm_num only [pow_succ,pow_zero,one_mul,mul_zero,neg_zero,zero_add] at hh
  exact hh

/-- Graph node BNC09-05: the radius wave source has
uniformly bounded second jets from C² radius/lapse and the lapse value.
This controls every mixed fourth radius derivative algebraically. -/
theorem bnc0905_radius_source_uniform (Λ B : ℝ) (hB : 0 ≤ B) :
    ∃ K ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
      ∀ ω r : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 ω D → ContDiffOn ℝ 2 r D →
      JetDist 2 D ω (fun _ => 0) B → JetDist 2 D r (fun _ => 0) B →
      (∀ p ∈ D, Real.exp (ω p) ≤ B) →
      JetDist 2 D (radiusForcing Λ (fun p => Real.exp (ω p)) r) (fun _ => 0) K := by
  obtain ⟨Be,hBe,he⟩ := gt22_expJets_uniform 2 B B hB hB
  refine ⟨|Λ/2| *(4*Be*B),by positivity,?_⟩
  intro D hD ω r cw cr bw br hExp
  have hm := jetBound_mul hD hBe hB cw.exp cr (he D hD ω cw bw hExp) br
  have hh := jetDist_const_mul hD (cw.exp.mul cr) contDiffOn_const hm (Λ/2)
  norm_num only [pow_succ,pow_zero,one_mul,mul_zero] at hh
  apply hh.congr (fun p _ => ?_) (fun _ _ => rfl)
  unfold radiusForcing
  ring

end CriticalCollapse.B05274
