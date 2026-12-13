module

public import CriticalCollapse.Proofs.RiEps.BackgroundGammaFirstRegistered
public import CriticalCollapse.Proofs.RiEps.BackgroundLapseSecondRegistered

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, background gamma
inputs): all five background value/first/mixed/second-u gamma rows
follow from landed RR-63A-U, primitive C3 solution/centre data and
centre-derived lapse transport. No numerical HU or gamma jet is
assumed. The second-u row retains the source logarithmic factor.
Here c,K are fixed compact-box parameters before cone and fields. -/
theorem background_gamma_second_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      let G := fun q => O q/partialV D r q
      ∀ p ∈ D,
      |G p| ≤ C*|p.1/p.2|^(c^2) ∧
      |partialU D G p| ≤ C*|p.1/p.2|^(c^2)/|p.1| ∧
      |partialV D G p| ≤ C*|p.1/p.2|^(c^2)/|p.2| ∧
      |partialU D (partialV D G) p| ≤ C*|p.1/p.2|^(c^2)/(|p.1| *|p.2|) ∧
      |partialU D (partialU D G) p| ≤ C*|p.1/p.2|^(c^2)/|p.1|^2*(1+Real.log |p.1/p.2|) := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    have hh := mul_pos (sub_pos.mpr hc1) (by nlinarith only [sq_nonneg c] : 0 < c^2+2)
    nlinarith only [hh]
  obtain ⟨Bg,hBg,Hgeo⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨C0,_hC0,BB,hBB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  obtain ⟨Ug,hUg,Cg,hCg,HG⟩ := background_gamma_first_registered hn hLambda hparam
  obtain ⟨Ul,hUl,Cl,hCl,HL⟩ := background_lapse_secondU_registered hn hLambda hparam
  let BT := bootstrapThreshold Lambda (c^2) K
  have hBT : 0 < BT := riaBc_threshold_positive hLambda hc hc1 hK
  let U0 := min (min UB BT) (min Ug Ul)
  let l := |Lambda/2|
  have hl : 0 ≤ l := abs_nonneg _
  let A := Cl+2*l*Cg*Bg+Cg^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := 1+Cg+Cg*A
  have hCCg : Cg ≤ C := by dsimp only [C]; linarith only [mul_nonneg hCg.le hA]
  have hCA : Cg*A ≤ C := by dsimp only [C]; linarith only [hCg]
  refine ⟨U0,⟨lt_min (lt_min hUB hBT) (lt_min hUg.1 hUl.1),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hUB1⟩,C,by dsimp [C]; positivity,?_⟩
  intro uIn huIn hcut O r phi hs hd D G p hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hcutB : |uIn| ≤ UB := hcut.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcutT : |uIn| ≤ BT := hcut.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcutG : |uIn| ≤ Ug := hcut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcutL : |uIn| ≤ Ul := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP1 := riaBc_threshold_p1 hLambda hc hc1 hK huIn hcutT
  have hclosure : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  obtain ⟨_H0,_H1,H2,_HBG2,_HBG3,_HBGM⟩ := HB c K uIn hparam huIn hcutB O r phi hs2 hd
  clear HB _H0 _H1 _HBG2 _HBG3 _HBGM
  have hGrows := HG uIn huIn hcutG O r phi hs hd p hp
  have hLrows := HL uIn huIn hcutL O r phi hs hd p hp
  let U := |p.1|
  let X := |p.1/p.2|
  have hU : 0 < U := abs_pos.mpr hp.2.1.ne
  have hU1 : U ≤ 1 := by
    dsimp only [U]
    rw [abs_of_neg hp.2.1]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcutB.trans hUB1
    linarith only [hh,hp.1]
  have hX : 1 ≤ X := by
    have hv : p.2 < 0 := (regionK_subset_D0 hK hp).2
    dsimp only [X]
    rw [abs_div]
    exact (one_le_div (abs_pos.mpr hv.ne)).2 (by rw [abs_of_neg hp.2.1,abs_of_neg hv]; exact neg_le_neg hp.2.2.1)
  have hLog : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hgeometry := (H2.1 p hp).1
  have hr0 : 0 ≤ r p := (hd.1 p hp).1
  have hrU : r p ≤ U := by
    have hh := hgeometry.2.2.2.2.2.1
    have hv : p.2 < 0 := (regionK_subset_D0 hK hp).2
    dsimp only [U]
    rw [abs_of_neg hp.2.1]
    linarith only [hh,hv,hp.2.1]
  have hQ : |partialU D r p| ≤ 1 := by
    rw [abs_of_neg (by linarith only [hgeometry.2.2.1] : partialU D r p < 0)]
    exact hgeometry.2.2.2.1.trans (by norm_num)
  have hscale := (Hgeo hp hU1 hr0 hrU).1
  have hP : ∀ q ∈ D, 0 < partialV D r q := by intro q hq; linarith only [(H2.1 q hq).1.1]
  have hGc : ContDiffOn ℝ 3 G D := hs.2.2.1.div
    (contDiffOn_partialV hs.2.2.2.1 hs.2.1) (fun q hq => (hP q hq).ne')
  have hGpos : ∀ q ∈ D, 0 < G q := fun q hq => div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)
  let H := fun q => Real.log (G q)
  have hHuu : |partialU D (partialU D H) p| ≤ (Cl+2*l*Cg*Bg)/U^2*(1+Real.log X) := by
    rw [(gamma_logU_higher_jets hs hclosure hP hp).1]
    have hXs : X^(c^2) ≤ Bg/U^2 := (le_div_iff₀ (sq_pos_of_pos hU)).2 (by nlinarith only [hscale])
    calc
      _ ≤ |partialU D (partialU D (fun q => Real.log (O q))) p|+
          l*(r p*|partialU D G p|+|G p| *|partialU D r p|) :=
        (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hr0]))
      _ ≤ Cl/U^2*(1+Real.log X)+l*(U*(Cg*X^(c^2)/U)+(Cg*X^(c^2))*1) := by
        exact add_le_add hLrows.1 (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hrU hGrows.2.1 (abs_nonneg _) hU.le)
            (mul_le_mul hGrows.1 hQ (abs_nonneg _) (by positivity))) hl)
      _ = Cl/U^2*(1+Real.log X)+(2*l*Cg)*X^(c^2) := by field_simp; ring
      _ ≤ Cl/U^2*(1+Real.log X)+(2*l*Cg)*(Bg/U^2) := by gcongr
      _ ≤ _ := by
        have hh := le_mul_of_one_le_right (show 0 ≤ 2*l*Cg*Bg/U^2 by positivity) hLog
        simp only [div_eq_mul_inv] at hh ⊢
        nlinarith only [hh]
  have hGuu : |partialU D (partialU D G) p| ≤ Cg*A*X^(c^2)/U^2*(1+Real.log X) := by
    rw [(gamma_pureU_log_jets hs.2.1 hGc hGpos hp).2.1,abs_mul]
    calc
      _ ≤ |G p| *(|partialU D (partialU D H) p|+|partialU D H p|^2) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_pow])
      _ ≤ (Cg*X^(c^2))*((Cl+2*l*Cg*Bg)/U^2*(1+Real.log X)+(Cg/U)^2) := by
        exact mul_le_mul hGrows.1 (add_le_add hHuu (pow_le_pow_left₀ (abs_nonneg _) hGrows.2.2.2.2.1 2))
          (by positivity) (by positivity)
      _ = (Cg*(Cl+2*l*Cg*Bg))*X^(c^2)/U^2*(1+Real.log X)+Cg^3*X^(c^2)/U^2 := by ring
      _ ≤ _ := by
        have hh := le_mul_of_one_le_right (show 0 ≤ Cg^3*X^(c^2)/U^2 by positivity) hLog
        dsimp only [A]
        simp only [div_eq_mul_inv] at hh ⊢
        nlinarith only [hh]
  exact ⟨hGrows.1.trans (by gcongr),hGrows.2.1.trans (by gcongr),
    hGrows.2.2.1.trans (by gcongr),hGrows.2.2.2.1.trans (by gcongr),
    hGuu.trans (by gcongr)⟩

end CriticalCollapse.RiEps
