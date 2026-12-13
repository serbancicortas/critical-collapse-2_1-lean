module

public import CriticalCollapse.Proofs.Skel.RIIE1_D2SHARP
public import CriticalCollapse.Proofs.Skel.BTHETA
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Geometry
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Assembly
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Boundary
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Physical
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Forcing
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Scalar
public import CriticalCollapse.Proofs.RrChainC.WeightWidths

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem Geom NCData O2Chain Rrx294 RiiEps MiscBGB

private theorem d2sharp_log_cap {s e M : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (he : e ≤ 1) (h : e*|Real.log s| ≤ M) :
    e*(1+Real.log (1/s)) ≤ 1+M := by
  rw [one_div,Real.log_inv,← abs_of_nonpos (Real.log_nonpos hs.le hs1)]
  linarith only [he,h]

private theorem d2sharp_chart_log_cap {n : ℕ} (hn : 4 ≤ n) {v e : ℝ}
    (hv : v < 0) (hv1 : |v| ≤ 1) (he : e ≤ 1)
    (h : e*|Real.log (|v|)| ≤ 4*Real.log 2) :
    e*(1+Real.log (1/|b0Vchart n v|)) ≤ 1+4*Real.log 2 := by
  have hv0 := abs_pos.mpr hv.ne
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : |b0Vchart n v| = |v|^(1/(2*(n : ℝ))) := by
    unfold b0Vchart
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hv0.le _)]
  have hlog2 : 0 ≤ 4*Real.log 2 := by positivity
  apply d2sharp_log_cap (by rw [hpow]; positivity)
    (by rw [hpow]; exact Real.rpow_le_one hv0.le hv1 (by positivity)) he
  rw [hpow,Real.log_rpow hv0,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(2*(n : ℝ)))]
  calc
    _ = (1/(2*(n : ℝ)))*(e*|Real.log (|v|)|) := by ring
    _ ≤ (1/(2*(n : ℝ)))*(4*Real.log 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have h' : 1/(2*(n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      exact (mul_le_mul_of_nonneg_right h' hlog2).trans_eq (one_mul _)

private theorem d2sharp_quotient_chart {m a : ℝ} {D : Set (ℝ × ℝ)}
    {f r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hm : 0 < m) (hv : p.2 < 0) :
    chartVPartial m a D f p / chartVPartial m a D r p = bondiRadial D r f p := by
  unfold chartVPartial bondiRadial
  exact mul_div_mul_left _ _ (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)).ne'

/-- Sharp second-radial scalar comparison on the audited interface. -/
theorem RIIE1_D2SHARP_of_skel
    (h_BTHETA : CriticalCollapse.Skel.BTHETA)
    (h_IIF_PHI : CriticalCollapse.Skel.IIF_PHI)
    (h_IIF_R : CriticalCollapse.Skel.IIF_R)
    (h_O2_BOOT : CriticalCollapse.Skel.O2_BOOT)
    (h_O2_ID : CriticalCollapse.Skel.O2_ID) : CriticalCollapse.Skel.RIIE1_D2SHARP := by
  intro n hn L hL c α
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let a := 1-1/(2*(n : ℝ))
  let h := a+2
  let β := h/(2*(n : ℝ))
  have ha : c^2 = a := b0Par_c_sq n hn
  have haEq : (b0c n)^2 = a := ha
  have ha0 : 7/8 ≤ a := by rw [← ha]; exact (b0Par_c_sq_mem n hn).1.1
  have ha1 : a ≤ 1 := by rw [← ha]; exact (b0Par_c_sq_mem n hn).1.2.le
  have ha' : -1 ≤ a := by linarith
  have hβ : 0 < β := div_pos (by dsimp only [h]; linarith only [ha0]) (by positivity)
  have hβ1 : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
    dsimp [h]
    linarith
  have hα : 2-α = β := by
    change 2-c^2*(c^2+1) = β
    rw [ha]
    dsimp [β,h,a]
    field_simp
    <;> ring
  obtain ⟨UG,hUG,Cw,hCw,k,hk,HG⟩ := d2sharp_characteristic hn hL
  obtain ⟨UW,hUW,_,EW,hEW,hEW16,HW⟩ := RrChainC.rr64bW_firstStripWidths hn hL
  obtain ⟨ηP,hηP,_,_⟩ := h_IIF_PHI n hn L hL
  let η₀ := min ηP (β/40)
  refine ⟨η₀,lt_min hηP (by positivity),(min_le_right _ _).trans_eq (by rw [hα]),?_⟩
  intro η hη θ B hB
  have hηSmall : η ≤ β/40 := hη.2.trans (min_le_right _ _)
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθ₀ : θ ≤ η/160 := div_le_div_of_nonneg_left hη.1.le (by norm_num) (by linarith only [hnR])
  let δ := η/2
  let τ := 2*θ
  let loss := 4*(a+1)*θ
  have hη0 : 0 < η := hη.1
  have hδ : 0 < δ := div_pos hη0 (by norm_num)
  have hδτ : τ ≤ δ := by dsimp only [τ,δ]; linarith only [hθ₀,hη.1]
  have hd : δ+3*τ ≤ η := by dsimp [δ,τ]; linarith
  have hLoss : 0 ≤ loss := by dsimp [loss]; positivity [show 0 ≤ a+1 by linarith]
  have hLossβ : loss ≤ β := by
    have hi := mul_le_mul_of_nonneg_right (show 4*(a+1) ≤ 8 by linarith) hθ.le
    dsimp only [loss]
    linarith only [hi,hθ₀,hηSmall,hη.1,hβ]
  let B₀ := max 1 B
  let Lx := 1+Real.log 2
  let Lv := 1+4*Real.log 2
  let H := Real.exp (B₀*Lx)
  let Dlog := H*B₀*(1+1/δ)
  let B₁ := 1+B₀*H+Dlog+B₀*(1+θ⁻¹)
  have hLx : 0 ≤ Lx := by dsimp [Lx]; positivity
  have hLv : 0 ≤ Lv := by dsimp [Lv]; positivity
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  have hBB₀ : B ≤ B₀ := le_max_right _ _
  have hB₀pos := zero_lt_one.trans_le hB₀
  have hHpos : 0 < H := Real.exp_pos _
  have hH : 1 ≤ H := Real.one_le_exp_iff.mpr (mul_nonneg hB₀pos.le hLx)
  have hDL0 : 0 ≤ Dlog := by dsimp only [Dlog]; positivity
  have hBH0 : 0 ≤ B₀*H := mul_nonneg hB₀pos.le hHpos.le
  have hB10 : 0 ≤ B₀*(1+θ⁻¹) := by positivity
  have hB₁ : 1 ≤ B₁ := by dsimp only [B₁]; linarith only [hDL0,hBH0,hB10]
  have hHH : H ≤ B₀*H := le_mul_of_one_le_left hHpos.le hB₀
  have hB₀H : B₀ ≤ B₀*H := le_mul_of_one_le_right hB₀pos.le hH
  have hHB₁ : B₀*H ≤ B₁ := by dsimp only [B₁]; linarith only [hDL0,hB10]
  have hDB₁ : Dlog ≤ B₁ := by dsimp only [B₁]; linarith only [hBH0,hB10]
  have hRB₁ : B₀+B₀*θ⁻¹ ≤ B₁ := by dsimp only [B₁]; linarith only [hDL0,hBH0]
  have hB₀B₁ : B₀ ≤ B₁ := hB₀H.trans hHB₁
  obtain ⟨Csc,hCsc,Hsc⟩ := d2sharp_scalar_rows (n := (n : ℝ)) ha' hθ hδτ hB₁ hLv
  let M := B₁+Csc
  have hB₁M : B₁ ≤ M := le_add_of_nonneg_right (zero_le_one.trans hCsc)
  have hSM : Csc ≤ M := le_add_of_nonneg_left (zero_le_one.trans hB₁)
  have hM : 1 ≤ M := hB₁.trans hB₁M
  have hBM : B ≤ M := hBB₀.trans (hB₀B₁.trans hB₁M)
  let AF := 48*(1+|L|)*(3*M^6)^4
  let AG := (M^5*(1+Cw^(2*(n : ℝ)-1))+|L| *(2*M^4))*B
  let A := 1+AF+AG
  have hAF : 0 ≤ AF := by dsimp [AF]; positivity
  have hAG : 0 ≤ AG := by dsimp [AG]; positivity
  have hA : 0 < A :=
    (zero_lt_one.trans_le (le_add_of_nonneg_right hAF)).trans_le (le_add_of_nonneg_right hAG)
  obtain ⟨Cb,hCb,HB⟩ := d2sharp_terminal (n := (n : ℝ)) hnR hB hCw hLoss hLossβ
  obtain ⟨C,hC,HC⟩ := d2sharp_characteristic_bound (L := L) (η := η) (loss := η)
    (outLoss := δ) hnR hη.1 hη.1 le_rfl (by dsimp only [δ]; linarith only [hηSmall,hβ1]) hCw hk hB.le hA hCb.le
    (by linarith only [hηSmall,hβ])
  let U := min UG (min UW (1/2 : ℝ))
  let E := min EW (min (1/(200*(n : ℝ)^2)) (1/16 : ℝ))
  have hU : 0 < U := lt_min hUG (lt_min hUW (by norm_num))
  have hE : 0 < E := lt_min hEW (lt_min (by positivity) (by norm_num))
  have hEcap : E ≤ 1/(200*(n : ℝ)^2) := (min_le_right _ _).trans (min_le_left _ _)
  have hE16 : E ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C,hC,U,hU,E,hE,hEcap,?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBackground _ ε hε ce S T DB Ω r φ
    D Ωε rε φε hSD hPert γ γε V dv dvε ell X Y inv R Φ scaled P Q dm uc Θ Θε Δ kernel
    hData hFirst hMatch p hp
  have cone {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg hZ).trans huIn.1,huIn.2⟩
  have he16 : ε ≤ 1/16 := ((hε.2.trans_le (min_le_left _ _)).le).trans hE16
  have heHalf : ε ∈ Ioo 0 (min (1/2 : ℝ) (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (hE16.trans (by norm_num)) le_rfl)⟩
  have he : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le,he16.trans (by norm_num)⟩
  have hce : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hearly : uIn < uEps ε := by
    have hUHalf : U ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ((bn01_between_iff huIn.2 (by linarith only [hUHalf,huIn.1]) hε.1).mpr
      (hε.2.trans_le (min_le_right _ _))).1
  obtain ⟨hDense,geo⟩ := HG uIn (cone (min_le_left _ _)) ε heHalf
  have physSol : IsDoubleNullSolution 3 L DB Ω r φ :=
    d2sharp_background_solution hn huIn.2 hV₀ hBackground
  have hTImage : T = B0.toUV n '' S := (d2sharp_firstStripV_image hL hε.1 hce).1
  have hTC : T = firstStripCommonDomain n c L ε uIn :=
    (d2sharp_firstStripV_image hL hε.1 hce).2
  have hTdiff : UniqueDiffOn ℝ (B0.toUV n '' S) := by
    rw [← hTImage,hTC]
    exact (firstStripCommonDomain_geometry hn ha hL hε.1 he16 hearly).1
  let u := p.1
  let v := p.2
  let b := uc v
  let W := V p
  obtain ⟨hpDB,hu,hx1,hb,hb0,_,hSeg,hW,hW1,hWb,hWu,hLower⟩ := geo p hp
  have hub : u ≤ b := hb.1
  have hwu : W ≤ Cw*(-u)^β := by simpa only [u,W,V,haEq,abs_of_neg hu,β,h] using hWu
  have hwb : W ≤ Cw*(-b)^β := by simpa only [b,W,V,uc,v,ce,c,haEq,abs_of_neg hb0,β,h] using hWb
  have hbx : -u ≤ 1 := by simpa only [u,abs_of_neg hu] using hx1
  have hWidth (z : ℝ × ℝ) (hz : z ∈ S) :=
    HW c ε uIn (by rw [ha]; dsimp [a]; field_simp <;> ring) hε.1
      ((hε.2.trans_le (min_le_left _ _)).le.trans (min_le_left EW _))
      (cone ((min_le_right _ _).trans (min_le_left _ _))).1 z hz.1 hz.2
  have hvz (z : ℝ × ℝ) (hz : z ∈ S) : z.2 < 0 := (hWidth z hz).2.1
  have hdPos (z : ℝ × ℝ) (hz : z ∈ S) : 0 < partialV DB r z ∧ 0 < partialV D rε z := by
    have hJ : 0 < 2*(n : ℝ)*|z.2|^(c^2) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (hvz z hz).ne) _)
    have hm : 0 < RrChainC.firstStripIndex c ε := by
      change 0 < 1/(2*(1-((1-ε)*c)^2))
      exact (o2C2w_logChartRatio n hn c ε ha he.1 he.2).1
    have hJe : 0 < 2*(RrChainC.firstStripIndex c ε)*|z.2|^(ce^2) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (hvz z hz).ne) _)
    obtain ⟨_,_,_,_,_,_,hD,hDe,_⟩ := hData z hz
    exact ⟨(mul_pos_iff_of_pos_left hJ).1 hD,(mul_pos_iff_of_pos_left hJe).1 hDe⟩
  have hDbClosure (z : ℝ × ℝ) (hz : z ∈ S) : z ∈ closure (interior DB) :=
    (closure_mono (interior_mono (fun q hq => (geo q hq).1))) (hDense hz)
  have hDeClosure (z : ℝ × ℝ) (hz : z ∈ S) : z ∈ closure (interior D) :=
    (closure_mono (interior_mono hSD)) (hDense hz)
  have hrPos (z : ℝ × ℝ) (hz : z ∈ S) : 0 < r z ∧ 0 < rε z := by
    have hz0 := abs_pos.mpr (hWidth z hz).1.ne
    have hh := hData z hz
    exact ⟨(div_pos hz0 hB).trans_le hh.1,(div_pos hz0 hB).trans_le hh.2.2.1⟩
  have hMain := HC u b v W ε hub hb0 hbx ⟨hW,hW1⟩ hε.1 hwb hwu physSol hPert
    (fun t ht => ⟨⟨(geo _ (hSeg t ht)).1,hDbClosure _ (hSeg t ht)⟩,
      (hrPos _ (hSeg t ht)).1,(hdPos _ (hSeg t ht)).1⟩)
    (fun t ht => ⟨⟨hSD (hSeg t ht),hDeClosure _ (hSeg t ht)⟩,
      (hrPos _ (hSeg t ht)).2,(hdPos _ (hSeg t ht)).2⟩)
  change |Δ p| ≤ C*ε*(|p.1|^(-2-η)+V p*|p.1|^(-(25/4 : ℝ)))
  rw [abs_of_neg hu]
  apply hMain
  · obtain ⟨hDatum,hRatio,_⟩ := hMatch p hp
    have hbS := hSeg b ⟨hub,le_rfl⟩
    have hR := d2sharp_radius_ratio (x := |u|) (s := |b|) (B := B)
      (abs_pos.mpr hu.ne) hB (abs_nonneg _) (hData p hp).2.2.1
      (hData _ hbS).2.2.2.1
    have hRatio0 := (div_pos (hdPos _ hbS).2 (hdPos p hp).2).le
    have hDatum' : |Δ (b,v)| ≤ B*ε*|b|^(-(a^2+5*a/2+1+loss)-1/2) := by
      convert hDatum using 1
      change B*ε*|b|^(-(a^2+5*a/2+1+loss)-1/2) =
        B*ε*|b|^(-(c^4+5*c^2/2+3/2+4*(c^2+1)*θ))
      rw [show c^4 = (c^2)^2 by ring,ha]
      dsimp only [loss]
      ring
    have hh := HB |u| W |b| ε _ _ _ (abs_pos.mpr hu.ne) hx1 hW hW1
      (abs_pos.mpr hb0.ne) hε.1.le
      (by rw [abs_of_neg hb0]; exact hwb) (by rw [abs_of_neg hu]; exact hwu)
      hR hRatio0 (by simpa only [X,Y,ha,u,W] using hRatio) hDatum'
    have huabs : |u| = -u := abs_of_neg hu
    simpa only [huabs] using hh
  · intro t ht
    let z : ℝ × ℝ := (t,v)
    let s := -t
    have hz : z ∈ S := hSeg t ht
    have ht0 : t < 0 := ht.2.trans_lt hb0
    have hs : 0 < s := neg_pos.mpr ht0
    have hsz : |z.1| = s := abs_of_neg ht0
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hWt,_⟩ := geo z hz
    have hs1 : s ≤ 1 := hsz ▸ (hWidth z hz).2.2.2.1
    obtain ⟨hr,hrMax,hre,hreMax,hue,hdu,hD,hDe,hlo,hγ,hγMax,hN,hf,hΘ,hgLog,hdLog⟩ := hData z hz
    let zV := toUV n z
    have hzV : zV ∈ T := hTImage.symm ▸ mem_image_of_mem _ hz
    obtain ⟨hR,hRu,hQ,hP⟩ := hFirst zV hzV
    obtain ⟨exR,exRu,_⟩ := d2sharp_difference_partials (ε := 0) hn hvz (fun q hq => (geo q hq).1)
      hSD hTdiff hz
      (physSol.2.2.2.1.differentiableOn (by norm_num) z (geo z hz).1)
      (hPert.2.2.2.1.differentiableOn (by norm_num) z (hSD hz))
    obtain ⟨_,exQ,exP⟩ := d2sharp_difference_partials hn hvz (fun q hq => (geo q hq).1)
      hSD hTdiff hz
      (physSol.2.2.2.2.1.differentiableOn (by norm_num) z (geo z hz).1)
      (hPert.2.2.2.2.1.differentiableOn (by norm_num) z (hSD hz))
    have vs : |zV.2| = W := rfl
    have us : |zV.1| = s := hsz
    have exR' : R zV = rε z := exR
    have exRu' : differenceU T R rb zV = partialU D rε z-partialU DB r z := by
      rw [hTImage]
      simpa only [sub_zero,one_mul] using exRu
    have exQ' : Q zV = partialU D φε z-(1-ε)*partialU DB φ z := by
      dsimp only [Q]
      rw [hTImage]
      exact exQ
    have exP' : P zV = dvε φε z-(1-ε)*dv φ z := by
      dsimp only [P]
      rw [hTImage]
      exact exP
    have hR' : |rε z-r z| ≤ B*θ⁻¹*ε*s^(a+2-θ) := by
      rw [exR',us,ha] at hR
      exact hR
    have hRu' : |partialU D rε z-partialU DB r z| ≤ B*θ⁻¹*ε*s^(2-θ) := by
      rwa [exRu',us] at hRu
    have hQ' : |partialU D φε z-(1-ε)*partialU DB φ z| ≤
        B*θ⁻¹^2*ε*s^((a-1)/2-2*θ) := by
      rwa [exQ',us,ha] at hQ
    have hP' : |dvε φε z-(1-ε)*dv φ z| ≤ B*θ⁻¹^2*ε*
        (s^(a+1-2*θ)+(1+Real.log (1/W))*W^((n : ℝ)-1)*s^(-(1/2 : ℝ))) := by
      rwa [exP',us,ha,vs] at hP
    let Y₀ := W^(2*(n : ℝ)-1)
    let X₀ := fun x : ℝ => x^h
    have hY : 0 < Y₀ := Real.rpow_pos_of_pos hW _
    have hX : 0 < X₀ s := Real.rpow_pos_of_pos hs _
    have he0 : 0 ≤ ε := he.1
    have he1 : ε ≤ 1 := he.2
    have hEllX : 0 ≤ ell s := by
      change 0 ≤ 1+Real.log (1/s)
      rw [one_div,Real.log_inv]
      linarith only [Real.log_nonpos hs.le hs1]
    have hEllV : 0 ≤ 1+Real.log (1/W) := by
      rw [one_div,Real.log_inv]
      linarith only [Real.log_nonpos hW.le hW1]
    have hCapX : ε*(1+Real.log (1/s)) ≤ Lx := d2sharp_log_cap hs hs1 he.2 (by
      simpa only [← hsz] using (hWidth z hz).2.2.2.2.2.1)
    have hCapV := d2sharp_chart_log_cap hn (hvz z hz) (hWidth z hz).2.2.2.2.1 he.2
      (hWidth z hz).2.2.2.2.2.2
    have hγε : 0 < γε z :=
      div_pos (hPert.2.2.2.2.2.1 z (hSD hz)) (hdPos z hz).2
    obtain ⟨hDRat,_,hDRel,_⟩ := d2sharp_log_rows hs hs1 hδ (zero_le_one.trans hB₀) he.1
      hD hDe hCapX (by
        dsimp only [dm] at hdLog
        rw [hsz] at hdLog
        exact hdLog.trans (by gcongr))
    obtain ⟨_,hGRat,_,hGDiff⟩ := d2sharp_log_rows hs hs1 hδ (zero_le_one.trans hB₀) he.1
      hγ hγε hCapX (by
        rw [← Real.log_div hγε.ne' hγ.ne']
        rw [hsz] at hgLog
        exact hgLog.trans (by gcongr))
    have hDRat' : |dv r z/dvε rε z| ≤ B₁ := by
      rw [abs_of_pos (div_pos hD hDe)]
      exact hDRat.trans (hHH.trans hHB₁)
    have hGRat' : |γε z| ≤ M*|γ z| := by
      rw [abs_of_pos hγε,abs_of_pos hγ]
      exact ((div_le_iff₀ hγ).1 hGRat).trans
        (mul_le_mul_of_nonneg_right (hHH.trans (hHB₁.trans hB₁M)) hγ.le)
    have hLoB : (X₀ s+Y₀)/B ≤ dv r z := by simpa only [X,Y,X₀,Y₀,h,ha,hsz,z,V,W,v] using hlo
    have hLo : (X₀ s+Y₀)/B₁ ≤ dv r z :=
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ X₀ s+Y₀) hB
        (hBB₀.trans hB₀B₁)).trans hLoB
    have hLoE : (X₀ s+Y₀)/B₁ ≤ dvε rε z := by
      have hHpos : 0 < H := Real.exp_pos _
      have hD' := (div_le_iff₀ hDe).1 hDRat
      calc
        _ ≤ (X₀ s+Y₀)/(B*H) := div_le_div_of_nonneg_left (by positivity)
          (mul_pos hB hHpos) ((mul_le_mul_of_nonneg_right hBB₀ hHpos.le).trans hHB₁)
        _ = ((X₀ s+Y₀)/B)/H := by rw [div_div]
        _ ≤ (dv r z)/H := div_le_div_of_nonneg_right hLoB hHpos.le
        _ ≤ _ := (div_le_iff₀ hHpos).2 (hD'.trans_eq (mul_comm _ _))
    have hBB₁ : B ≤ B₁ := hBB₀.trans hB₀B₁
    have hθPow : 0 ≤ θ⁻¹^2 := sq_nonneg _
    have hPcoef : B*θ⁻¹^2*ε ≤ B₁*θ⁻¹^2*ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB₁ hθPow) he0
    have hFsz : |dv φ z| ≤ B₁*(s^(a+1)+W^((n : ℝ)-1)*s^(-(1/2 : ℝ))) := by
      have HH : |dv φ z| ≤ B*(s^(a+1)+W^((n : ℝ)-1)*s^(-(1/2 : ℝ))) := by
        simpa only [hsz,ha,V,W,z,v,add_comm (s^(a+1))] using hf
      exact HH.trans (by gcongr)
    have hNsz : |partialU DB φ z| ≤ B₁*s^(-(1 : ℝ)) :=
      (hsz ▸ hN).trans (by gcongr)
    obtain ⟨hfR,hfeR,hNR,hFR,hQR⟩ := Hsc (f := dv φ z) (fe := dvε φε z)
      (d := dv r z) (de := dvε rε z) hs hs1 hW hW1 he
      (by simpa only [W,V,z,v] using hCapV)

      hLo hLoE hDRat' (hDRel.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDB₁ he0) (Real.rpow_nonneg hs.le _)))
      hFsz (hP'.trans (mul_le_mul_of_nonneg_right hPcoef (by positivity)))
      hNsz (hQ'.trans (mul_le_mul_of_nonneg_right hPcoef (Real.rpow_nonneg hs.le _)))
    have hm : 0 < RrChainC.firstStripIndex c ε :=
      (o2C2w_logChartRatio n hn c ε ha he.1 he.2).1
    rw [show dv φ z/dv r z = bondiRadial DB r φ z from d2sharp_quotient_chart hn0 (hvz z hz)]
      at hfR hFR
    rw [show dvε φε z/dvε rε z = bondiRadial D rε φε z from d2sharp_quotient_chart hm (hvz z hz)]
      at hfeR hFR
    have hRcoef : B*θ⁻¹ ≤ M :=
      (mul_le_mul_of_nonneg_right hBB₀ (inv_nonneg.mpr hθ.le)).trans
        ((le_add_of_nonneg_left hB₀pos.le).trans (hRB₁.trans hB₁M))
    have hθδ : θ ≤ δ := by dsimp only [τ] at hδτ; linarith only [hδτ,hθ]
    have hRδ : |rε z-r z| ≤ M*ε*s^(a+2-δ) :=
      hR'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hRcoef he.1)
        (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith only [hθδ]))
        (Real.rpow_nonneg hs.le _) (mul_nonneg (zero_le_one.trans hM) he.1))
    have hRuδ : |partialU D rε z-partialU DB r z| ≤ M*ε*s^(2-δ) :=
      hRu'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hRcoef he.1)
        (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith only [hθδ]))
        (Real.rpow_nonneg hs.le _) (mul_nonneg (zero_le_one.trans hM) he.1))
    have hRw : s/M ≤ r z := (div_le_div_of_nonneg_left hs.le hB hBM).trans (hsz ▸ hr)
    have hRew : s/M ≤ rε z := (div_le_div_of_nonneg_left hs.le hB hBM).trans (hsz ▸ hre)
    have hRMax : |r z| ≤ M*s := by
      rw [abs_of_pos (hrPos z hz).1]
      exact (hsz ▸ hrMax).trans (mul_le_mul_of_nonneg_right hBM hs.le)
    have hReMax : |rε z| ≤ M*s := by
      rw [abs_of_pos (hrPos z hz).2]
      exact (hsz ▸ hreMax).trans (mul_le_mul_of_nonneg_right hBM hs.le)
    have hdu' : |partialU DB r z| ≤ M := hdu.trans hBM
    have hduE : |partialU D rε z| ≤ M := by
      have hθbound : 2-θ ≥ 0 := by linarith only [hθ₀,hηSmall,hβ1]
      have hsmall := Real.rpow_le_one hs.le hs1 hθbound
      calc
        _ = |(partialU D rε z-partialU DB r z)+partialU DB r z| := by congr 1; ring
        _ ≤ |partialU D rε z-partialU DB r z|+|partialU DB r z| := abs_add_le _ _
        _ ≤ B*θ⁻¹*ε*s^(2-θ)+B := add_le_add hRu' hdu
        _ ≤ B₀*θ⁻¹+B₀ := by
          have hh : ε*s^(2-θ) ≤ 1 := by
            simpa only [one_mul,mul_one] using mul_le_mul he1 hsmall (Real.rpow_nonneg hs.le _) zero_le_one
          have hC' : B*θ⁻¹ ≤ B₀*θ⁻¹ := mul_le_mul_of_nonneg_right hBB₀ (inv_nonneg.mpr hθ.le)
          refine add_le_add ?_ hBB₀
          rw [mul_assoc]
          exact ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B*θ⁻¹)).trans_eq (mul_one _)).trans hC' 
        _ ≤ M := (add_comm _ _).le.trans (hRB₁.trans hB₁M)
    have hGL : γ z ≤ M*s^a/(X₀ s+Y₀) := by
      have hh : γ z ≤ B*s^a/(X₀ s+Y₀) := by
        simpa only [hsz,ha,X,Y,X₀,Y₀,h,V,W,z,v] using hγMax
      exact hh.trans (by gcongr)
    have hGδ : |γε z-γ z| ≤ M*ε*s^(-δ)*|γ z| :=
      hGDiff.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDB₁.trans hB₁M) he0)
          (Real.rpow_nonneg hs.le _)) (abs_nonneg _))
    have hτ0 : 0 ≤ τ := mul_nonneg (by norm_num) hθ.le
    have hδη : δ ≤ η := by dsimp only [δ]; linarith only [hη0]
    have hFbound := d2sharp_primary_forcing (n := (n : ℝ)) (L := L)
      hs hs1 hW hW1 hδ.le hδ.le ha' hτ0 hM he0 he1
      hRw hRew hRMax hReMax hRδ hdu' hduE hRuδ
      (d2sharp_capped_gamma hs hY (zero_le_one.trans hM) hγ.le hGL) hGRat' hGδ
      (hfR.trans (by gcongr)) (hfeR.trans (by gcongr))
      (hNR.trans (by gcongr)) (hFR.trans (by gcongr)) (hQR.trans (by gcongr))
    have hPowers (q : ℝ) : s^(q-(δ+3*τ)) ≤ s^(q-η) :=
      Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith only [hd])
    have hK := (hMatch p hp).2.2 t ht |>.2
    have hK0 : 0 ≤ kernel p t := by dsimp [kernel]; positivity
    have hKB : kernel p t ≤ B*Real.sqrt (s/(-u))*((X₀ s+Y₀)/(X₀ (-u)+Y₀))^2 := by
      simpa only [kernel,hsz,abs_of_neg ht0,abs_of_neg hu,X,Y,X₀,Y₀,V,W,h,ha,u] using hK
    refine ⟨hKB.trans_eq (by ring),?_,?_⟩
    · change |bondiSecondSource L D Ωε rε φε z-(1-ε)*bondiSecondSource L DB Ω r φ z| ≤ _
      rw [d2sharp_source_formula,d2sharp_source_formula]
      refine hFbound.trans ?_
      have hA' : AF ≤ A :=
        (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hAG)
      have hOut : 0 ≤ min 1 (Y₀/X₀ s) :=
        le_min zero_le_one (div_nonneg hY.le hX.le)
      have hIn : 0 ≤ min 1 (X₀ s/Y₀) :=
        le_min zero_le_one (div_nonneg hX.le hY.le)
      have hJ₂ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPowers (-5/2)) hOut)
          (Real.rpow_nonneg hW.le (-(n : ℝ)))) (Real.rpow_nonneg hW.le (-δ))
      have hJ₃ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPowers (-3/2))
            (Real.rpow_nonneg hW.le (-3*(n : ℝ)))) hIn) (pow_nonneg hOut 3))
        (Real.rpow_nonneg hW.le (-δ))
      have hJ := add_le_add (add_le_add (hPowers (-3)) hJ₂) hJ₃
      exact mul_le_mul (mul_le_mul_of_nonneg_right hA' he0) hJ
        (by positivity) (mul_nonneg hA.le he0)
    · have hUp (q : ℝ) : s^(q-δ) ≤ s^(q-η) :=
        Real.rpow_le_rpow_of_exponent_ge hs hs1 (sub_le_sub_left hδη q)
      have hεM : 0 ≤ M*ε := mul_nonneg (zero_le_one.trans hM) he0
      have hΓη : |γε z-γ z| ≤ M*ε*s^(-η)*|γ z| :=
        hGδ.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by simpa only [zero_sub] using hUp 0) hεM)
          (abs_nonneg _))
      have hRη : |rε z-r z| ≤ M*ε*s^(a+2-η) :=
        hRδ.trans (mul_le_mul_of_nonneg_left (hUp (a+2)) hεM)
      have hRuη : |partialU D rε z-partialU DB r z| ≤ M*ε*s^(2-η) :=
        hRuδ.trans (mul_le_mul_of_nonneg_left (hUp 2) hεM)
      have hK' : kernel p t ≤ M*Real.sqrt (s/(-u))*((X₀ s+Y₀)/(X₀ (-u)+Y₀))^2 :=
        hKB.trans (by gcongr)
      have hx0 : 0 < -u := neg_pos.mpr hu
      have hWt' : W ≤ Cw*s^β := by simpa only [V,W,z,v,hsz,abs_of_neg ht0,haEq,β,h] using hWt
      have hh := d2sharp_coefficient_weight (L := L) hnR hx0 hs hs1 hW hCw hM he
        hWt' hK0 hK' hRw hRew hReMax hRη hdu' hRuη hγ.le hGL hΓη
      let damp := (-u)^(-(1/2 : ℝ))*(X₀ s+Y₀)*s^(a+3/2-η)/(X₀ (-u)+Y₀)^2
      let Θbound := s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*(n : ℝ))*min 1 ((Y₀/X₀ s)^2) +
        if Y₀ < X₀ s then (X₀ s)^(-(2 : ℝ))*(k*W^(2*(n : ℝ)/h))^(-(1/2 : ℝ))*
          W^((n : ℝ)-1)*(s^(a+1)+s^(-(1/2 : ℝ))*W^((n : ℝ)-1)) else 0
      have hΘb : |Θ z| ≤ B*Θbound := by
        have hLower' : k*W^(2*(n : ℝ)/h) ≤ |b| := by
          simpa only [b,W,V,haEq,h,uc,v,ce,c] using hLower
        have hlow := Real.rpow_le_rpow_of_nonpos
          (mul_pos hk (Real.rpow_pos_of_pos hW _)) hLower' (by norm_num : -(1/2 : ℝ) ≤ 0)
        have hvAng : |z.2|^(-(3/2 : ℝ)) = W^(-3*(n : ℝ)) :=
          d2sharp_angular_weight hn (hvz z hz)
        have hΘ' : |Θ z| ≤ B*(s^(-(2 : ℝ)) +
            s^(-(1/2 : ℝ))*W^(-3*(n : ℝ))*min 1 ((Y₀/X₀ s)^2) +
            (if Y₀ < X₀ s then (X₀ s)^(-(2 : ℝ))*|b|^(-(1/2 : ℝ))*W^((n : ℝ)-1)*
              (s^(a+1)+s^(-(1/2 : ℝ))*W^((n : ℝ)-1)) else 0)) := by
          simpa only [hsz,hvAng,X,Y,V,W,z,v,b,ha,X₀,Y₀,h] using hΘ
        apply hΘ'.trans
        dsimp only [Θbound]
        split_ifs
        · gcongr
        · rfl
      have hdamp : 0 ≤ damp := by dsimp only [damp]; positivity
      have hΘ₀ : 0 ≤ Θbound :=
        nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hΘb) hB
      have hAG' : AG ≤ A :=
        le_add_of_nonneg_left (add_nonneg zero_le_one hAF)
      have hh' : kernel p t*|(1-ε)*(bondiSecondCoefficient L D Ωε rε z-
        bondiSecondCoefficient L DB Ω r z)| ≤
        (M^5*(1+Cw^(2*(n : ℝ)-1))+|L| *(2*M^4))*ε*damp := by
        simpa only [damp, X₀, Y₀, h, a, bondiSecondCoefficient, γ, γε, mul_assoc] using hh
      change kernel p t*|(1-ε)*(bondiSecondCoefficient L D Ωε rε z -
        bondiSecondCoefficient L DB Ω r z)*Θ z| ≤ A*ε*damp*Θbound
      rw [abs_mul,← mul_assoc]
      calc
        _ ≤ ((M^5*(1+Cw^(2*(n : ℝ)-1))+|L| *(2*M^4))*ε*damp)*(B*Θbound) :=
          mul_le_mul hh' hΘb (abs_nonneg _) (by dsimp [damp]; positivity)
        _ = AG*ε*damp*Θbound := by dsimp only [AG]; ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAG' he0) hdamp)
          hΘ₀
end CriticalCollapse.Cond
