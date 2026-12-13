module

public import CriticalCollapse.Proofs.RiEps.GammaPureUJets
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven
public import CriticalCollapse.Proofs.Riasm275.MetricRegion

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph nodes RIE-G01/RIE-DU (RIEOPEN-CLOSE §4.3):
finite within-domain gamma calculus converts the primitive first scalar,
lapse and geometric rows to four gamma bounds and both logarithmic
first jets. This analytic helper is not a named supplier contract. -/
theorem background_gamma_first_of_rows (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda : ℝ}
      {O r phi : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → D ⊆ closure (interior D) →
      (∀ q ∈ D, 0 < partialV D r q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X s : ℝ},
      0 < U → 0 < V → V ≤ U → 0 < X →
      0 ≤ r p → r p ≤ U → |partialV D r p| ≤ 1 →
      1/4 ≤ partialV D r p → |Lambda/2| ≤ B →
      r p*U*X^s ≤ B → U*V*X^s ≤ B →
      |O p| ≤ B*X^s →
      let G := fun q => O q/partialV D r q
      let H := fun q => Real.log (G q)
      |G p| ≤ B*X^s →
      |partialU D (fun q => Real.log (O q)) p| ≤ B^2/U →
      |partialU D phi p| ≤ B/U →
      |partialV D phi p| ≤ B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) →
      |G p| ≤ C*X^s ∧ |partialU D G p| ≤ C*X^s/U ∧
      |partialV D G p| ≤ C*X^s/V ∧
      |partialU D (partialV D G) p| ≤ C*X^s/(U*V) ∧
      |partialU D H p| ≤ C/U ∧ |partialV D H p| ≤ C/V := by
  let a := B^2+B^3
  let b := 4*B^2
  let m := a+B^3*(b+1)
  let C := 1+B+B*a+B*b+B*(a*b+m)+a+b
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hCB : B ≤ C := by
    dsimp only [C]
    linarith only [hB,ha,hb,hm,mul_nonneg hB ha,mul_nonneg hB hb,
      mul_nonneg ha hb,mul_nonneg hB (add_nonneg (mul_nonneg ha hb) hm)]
  have hCa : B*a ≤ C := by
    dsimp only [C]
    linarith only [hB,ha,hb,hm,mul_nonneg hB ha,mul_nonneg hB hb,
      mul_nonneg ha hb,mul_nonneg hB (add_nonneg (mul_nonneg ha hb) hm)]
  have hCb : B*b ≤ C := by
    dsimp only [C]
    linarith only [hB,ha,hb,hm,mul_nonneg hB ha,mul_nonneg hB hb,
      mul_nonneg ha hb,mul_nonneg hB (add_nonneg (mul_nonneg ha hb) hm)]
  have hCm : B*(a*b+m) ≤ C := by
    dsimp only [C]
    linarith only [hB,ha,hb,hm,mul_nonneg hB ha,mul_nonneg hB hb,
      mul_nonneg ha hb,mul_nonneg hB (add_nonneg (mul_nonneg ha hb) hm)]
  have hCA : a ≤ C := by
    dsimp only [C]
    linarith only [hB,ha,hb,hm,mul_nonneg hB ha,mul_nonneg hB hb,
      mul_nonneg ha hb,mul_nonneg hB (add_nonneg (mul_nonneg ha hb) hm)]
  have hCB' : b ≤ C := by
    dsimp only [C]
    linarith only [hB,ha,hb,hm,mul_nonneg hB ha,mul_nonneg hB hb,
      mul_nonneg ha hb,mul_nonneg hB (add_nonneg (mul_nonneg ha hb) hm)]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D Lambda O r phi hs hclosure hP p hp U V X s hU hV hVU hX0
    hr0 hrU hQ hPv hlB hrX hUVX hO' G H hG hLu hphiU hphiV
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hGc : ContDiffOn ℝ 3 G D := hs.2.2.1.div
    (contDiffOn_partialV hs.2.2.2.1 hs.2.1) (fun q hq => (hP q hq).ne')
  have hGpos : ∀ q ∈ D, 0 < G q := fun q hq =>
    div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)
  have hHc : ContDiffOn ℝ 3 H D := hGc.log (fun q hq => (hGpos q hq).ne')
  have hlogU : |partialU D H p| ≤ a/U := by
    rw [gamma_logU_of_solution hs hP hp]
    have hRX : r p*X^s ≤ B/U := (le_div_iff₀ hU).2 (by nlinarith only [hrX])
    calc
      _ ≤ |partialU D (fun q => Real.log (O q)) p|+|Lambda/2| *|G p| *r p := by
        simpa only [abs_mul,abs_of_nonneg hr0] using abs_sub
          (partialU D (fun q => Real.log (O q)) p) ((Lambda/2)*G p*r p)
      _ ≤ B^2/U+B*(B*X^s)*r p := by gcongr
      _ = B^2/U+B^2*(r p*X^s) := by ring
      _ ≤ B^2/U+B^2*(B/U) := by gcongr
      _ = _ := by dsimp [a]; ring
  have hlogV : |partialV D H p| ≤ b/V :=
    (gammaLogV_bound_of_solution hs2 hp hB hU hV hr0 hrU hPv hphiV)
  have hujet := (gamma_pureU_log_jets hs.2.1 hGc hGpos hp).1
  have hvjet (q : ℝ × ℝ) (hq : q ∈ D) : partialV D G q = G q*partialV D H q := by
    rw [GT03.partialV_log (hs.2.1 q hq) (hGc.differentiableOn (by norm_num) q hq) (hGpos q hq).ne']
    field_simp [(hGpos q hq).ne']
  have hGu : |partialU D G p| ≤ B*a*X^s/U := by rw [hujet,abs_mul]; exact (mul_le_mul hG hlogU (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
  have hGv : |partialV D G p| ≤ B*b*X^s/V := by rw [hvjet p hp,abs_mul]; exact (mul_le_mul hG hlogV (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
  have hphiV' : |partialV D phi p| ≤ B/V := by
    have hw : U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) ≤ V⁻¹ := by
      have hh := Real.rpow_le_rpow_of_nonpos hV hVU (by norm_num : (-(1:ℝ)/2) ≤ 0)
      calc
        _ ≤ V^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) := by gcongr
        _ = V⁻¹ := by rw [← Real.rpow_add hV]; norm_num; exact Real.rpow_neg_one V
    calc
      _ ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) := by simpa only [mul_assoc] using hphiV
      _ ≤ B*V⁻¹ := by gcongr
      _ = _ := by ring
  have hLuv : |partialU D (partialV D (fun q => Real.log (O q))) p| ≤ a/(U*V) := by
    have hw := (hs.2.2.2.2.2.2 p hp).2.2.1
    have heq : partialU D (partialV D (fun q => Real.log (O q))) p =
        -partialU D phi p*partialV D phi p+(Lambda/2)*O p := by linarith only [hw]
    rw [heq]
    calc
      _ ≤ |partialU D phi p| *|partialV D phi p|+|Lambda/2| *|O p| := by simpa only [abs_mul,abs_neg] using abs_add_le (-partialU D phi p*partialV D phi p) ((Lambda/2)*O p)
      _ ≤ (B/U)*(B/V)+B*(B*X^s) := by gcongr
      _ = (B^2+B^2*(U*V*X^s))/(U*V) := by field_simp
      _ ≤ (B^2+B^2*B)/(U*V) := by gcongr
      _ = _ := by dsimp [a]; ring
  have hHuv : |partialU D (partialV D H) p| ≤ m/(U*V) := by
    rw [(gamma_logU_higher_jets hs hclosure hP hp).2.2]
    have hRX : r p*X^s ≤ B/U := (le_div_iff₀ hU).2 (by nlinarith only [hrX])
    have hGX : X^s ≤ B/(U*V) := (le_div_iff₀ (mul_pos hU hV)).2 (by nlinarith only [hUVX])
    calc
      _ ≤ |partialU D (partialV D (fun q => Real.log (O q))) p|+
          |Lambda/2| *(r p*|partialV D G p|+|G p| *|partialV D r p|) :=
        (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hr0]))
      _ ≤ a/(U*V)+B*(r p*(B*b*X^s/V)+(B*X^s)*1) := by gcongr
      _ = a/(U*V)+B*(B*b/V*(r p*X^s)+B*X^s) := by ring
      _ ≤ a/(U*V)+B*(B*b/V*(B/U)+B*(B/(U*V))) := by gcongr
      _ = _ := by dsimp [m]; ring
  have hmix : partialU D (partialV D G) p =
      partialU D G p*partialV D H p+G p*partialU D (partialV D H) p := by
    rw [partialU_congr hvjet hp,partialU_mul (hs.2.1 p hp)
      (hGc.differentiableOn (by norm_num) p hp) (differentiableWithinAt_partialV (hHc.of_le (by norm_num)) hs.2.1 hp)]
  have hGuv : |partialU D (partialV D G) p| ≤ B*(a*b+m)*X^s/(U*V) := by
    rw [hmix]
    calc
      _ ≤ |partialU D G p| *|partialV D H p|+|G p| *|partialU D (partialV D H) p| := by simpa only [abs_mul] using abs_add_le (partialU D G p*partialV D H p) (G p*partialU D (partialV D H) p)
      _ ≤ (B*a*X^s/U)*(b/V)+(B*X^s)*(m/(U*V)) := by gcongr
      _ = _ := by ring
  exact ⟨hG.trans (by gcongr),hGu.trans (by gcongr),hGv.trans (by gcongr),
    hGuv.trans (by gcongr),hlogU.trans (by gcongr),hlogV.trans (by gcongr)⟩

/-- Graph nodes RIE-G01/RIE-DU (RIEPS-CLOSE §4.2 and
RIEOPEN-CLOSE §4.3): four background gamma rows and both first
logarithmic jets follow directly from the landed RR-63A-U package
and primitive C3 solution/centre data. The mixed gamma identity is
proved within the closed domain. There is no numerical HU premise.
Here c,K are fixed compact-box parameters, before the cone and fields. -/
theorem background_gamma_first_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      let G := fun q => O q/partialV D r q
      let H := fun q => Real.log (G q)
      ∀ p ∈ D,
      |G p| ≤ C*|p.1/p.2|^(c^2) ∧
      |partialU D G p| ≤ C*|p.1/p.2|^(c^2)/|p.1| ∧
      |partialV D G p| ≤ C*|p.1/p.2|^(c^2)/|p.2| ∧
      |partialU D (partialV D G) p| ≤ C*|p.1/p.2|^(c^2)/(|p.1| *|p.2|) ∧
      |partialU D H p| ≤ C/|p.1| ∧
      |partialV D H p| ≤ C/|p.2| := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    have hh := mul_pos (sub_pos.mpr hc1) (by nlinarith only [sq_nonneg c] : 0 < c^2+2)
    nlinarith only [hh]
  obtain ⟨Bg,hBg,Hgeo⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨C0,_hC0,BB,hBB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  let BT := bootstrapThreshold Lambda (c^2) K
  have hBT : 0 < BT := riaBc_threshold_positive hLambda hc hc1 hK
  let U0 := min UB BT
  let B := 1+BB+Bg+|Lambda/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBBb : BB ≤ B := by dsimp [B]; linarith only [hBg,abs_nonneg (Lambda/2)]
  have hBgb : Bg ≤ B := by dsimp [B]; linarith only [hBB,abs_nonneg (Lambda/2)]
  have hlB : |Lambda/2| ≤ B := by dsimp [B]; linarith only [hBB,hBg]
  obtain ⟨C,hC,Hfirst⟩ := background_gamma_first_of_rows B hB
  refine ⟨U0,⟨lt_min hUB hBT,(min_le_left _ _).trans hUB1⟩,C,hC,?_⟩
  intro uIn huIn hcut O r phi hs hd D G H p hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hP1 := riaBc_threshold_p1 hLambda hc hc1 hK huIn (hcut.trans (min_le_right _ _))
  have hclosure : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  obtain ⟨H0,H1,H2,_HBG2,_HBG3,_HBGM⟩ :=
    HB c K uIn hparam huIn (hcut.trans (min_le_left _ _)) O r phi hs2 hd
  clear HB _HBG2 _HBG3 _HBGM
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hv : p.2 < 0 := (hD0 hp).2
  let U := |p.1|
  let V := |p.2|
  let X := |p.1/p.2|
  have hU : 0 < U := abs_pos.mpr hp.2.1.ne
  have hV : 0 < V := abs_pos.mpr hv.ne
  have hU1 : U ≤ 1 := by
    dsimp only [U]
    rw [abs_of_neg hp.2.1]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcut.trans ((min_le_left _ _).trans hUB1)
    linarith only [hp.1,hh]
  have hVU : V ≤ U := by dsimp only [U,V]; rw [abs_of_neg hp.2.1,abs_of_neg hv]; exact neg_le_neg hp.2.2.1
  have hX : 1 ≤ X := by dsimp only [X]; rw [abs_div]; exact (one_le_div hV).2 hVU
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hr0 : 0 ≤ r p := (hd.1 p hp).1
  have hgeometry := (H2.1 p hp).1
  have hrU : r p ≤ U := by
    have hh := hgeometry.2.2.2.2.2.1
    dsimp only [U]
    rw [abs_of_neg hp.2.1]
    linarith only [hh,hv,hp.2.1]
  have hQ : |partialV D r p| ≤ 1 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hgeometry.1)]
    exact hgeometry.2.1.trans (by norm_num)
  have hP : ∀ q ∈ D, 0 < partialV D r q := by
    intro q hq
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (H2.1 q hq).1.1
  have hGpos : ∀ q ∈ D, 0 < G q := fun q hq =>
    div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)
  obtain ⟨_hg0,_hglo,_hghi,_hrd,_hrlo,_hrhi,_hrv,_hrvc,_hru,_hrm,_henergy,_hlog,hOlo,hO,_hGlo,hGhi⟩ := H0 p hp
  have hO' : |O p| ≤ B*X^(c^2) := by
    rw [abs_of_pos (hs.2.2.2.2.2.1 p hp)]
    exact hO.trans (by simpa only [X,abs_div] using mul_le_mul_of_nonneg_right hBBb (Real.rpow_nonneg (abs_nonneg (p.1/p.2)) (c^2)))
  have hG : |G p| ≤ B*X^(c^2) := by
    rw [abs_of_pos (hGpos p hp)]
    exact hGhi.trans (by simpa only [X,abs_div] using mul_le_mul_of_nonneg_right hBBb (Real.rpow_nonneg (abs_nonneg (p.1/p.2)) (c^2)))
  have hgains := Hgeo hp hU1 hr0 hrU
  have hrX : r p*U*X^(c^2) ≤ B := hgains.2.2.2.1.trans hBgb
  have hUVX : U*V*X^(c^2) ≤ B := hgains.2.1.trans hBgb
  have hLu : |partialU D (fun q => Real.log (O q)) p| ≤ B^2/U := by
    have hOu := (H1 p hp).2.2.2.2.2.2.2.2.2.2.1
    have hOu' : |partialU D O p| ≤ BB*X^(c^2)/U := by simpa only [X,abs_div] using hOu
    have hLow : BB⁻¹*X^(c^2) ≤ O p := by simpa only [X,abs_div] using hOlo
    rw [GT03.partialU_log (hs.2.1 p hp) (hs.2.2.1.differentiableOn (by norm_num) p hp)
      (hs.2.2.2.2.2.1 p hp).ne']
    rw [abs_mul,abs_inv,abs_of_pos (hs.2.2.2.2.2.1 p hp)]
    calc
      _ = |partialU D O p|/O p := by ring
      _ ≤ (BB*X^(c^2)/U)/(BB⁻¹*X^(c^2)) := by gcongr
      _ = BB^2/U := by field_simp [hBB.ne', (Real.rpow_pos_of_pos hX0 (c^2)).ne']
      _ ≤ B^2/U := by gcongr
  have hphiV : |partialV D phi p| ≤ BB*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) := by
    have hh := (H2.2.1 p hp).2.1
    simpa only [U,V,abs_mul,Real.mul_rpow (abs_nonneg p.1) (abs_nonneg p.2),mul_assoc] using hh
  exact Hfirst hs hclosure hP hp hU hV hVU hX0 hr0 hrU hQ hgeometry.1 hlB hrX hUVX
    hO' hG hLu ((H2.2.1 p hp).1.trans (by gcongr)) (hphiV.trans (by gcongr))

end CriticalCollapse.RiEps
