module

public import CriticalCollapse.Proofs.BnChainC.ExplicitConeData
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.B03265.CornerReference
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.Prio9.NullJets

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set B0 B0x287 Elem BnChainA Bnc181 B03265 Gcc258 DoubleNull

/-- Def. 6.1, in the original barred
coordinate. The centre-chart Jacobian cancels from the lapse-to-slope
ratio, and the remaining Jacobian converts the radius slope.
The same expression is valid at zero by the nonnegative branch. -/
private theorem physicalConeLapse_oldV {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ ε : ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ)
    (hmono : ∀ p ∈ b0D uIn, (1:ℝ)/2 ≤
      partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hExt : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    {p : ℝ × ℝ} (hpD : p ∈ b0P n uIn V0) :
    let s := partialV (b0P n uIn V0) r
    0 < s p ∧ (p.1 = uEps ε →
      bnc09PhysicalConeLapse n uIn V0 ε Ω2 r p.2 =
      Real.exp ((1-ε)^2 * Real.log (Ω2 p / s p) +
        Real.log (s p) + ε*(2-ε)*Real.log 2)) := by
  intro s
  by_cases hV : p.2 < 0
  · let v := b0vOfV n p.2
    have hn1 : 1 ≤ n := by omega
    have hv : v < 0 := b0vOfV_neg hV
    have he : b0Vchart n v = p.2 := b0Vchart_b0vOfV hn1 hV
    have hpv : (p.1,v) ∈ b0D uIn :=
      ⟨hpD.1,(b0Vchart_le_iff hn1 hpD.2.1 hv).mp (he ▸ hpD.2.2.1),hv⟩
    let J := 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)
    have hJ : 0 < J := mul_pos (by exact_mod_cast (show 0 < 2*n by omega))
      (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)
    have hsI := (Prio9.bn06_backgroundChart hn huIn hV0 hs).2.1 (p.1,v) hpv
    change partialV (b0D uIn) (fun q => r (toUV n q)) (p.1,v) =
      partialV (b0P n uIn V0) r (p.1,b0Vchart n v) /
        (2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)) at hsI
    rw [he,Prod.mk.eta] at hsI
    change _ = s p / J at hsI
    have hsp : 0 < s p := by
      apply (div_pos_iff_of_pos_right hJ).mp
      rw [← hsI]
      linarith [hmono (p.1,v) hpv]
    refine ⟨hsp,?_⟩
    intro ha
    have hpaper : paperLapse n Ω2 (p.1,v) = Ω2 p / J := by
      change Ω2 (p.1,b0Vchart n v) / (2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)) = _
      rw [he,Prod.mk.eta]
    rw [bnc09PhysicalConeLapse,ite_eq_left hV]
    simp only [GammaCe.inverseOutgoingChart_eq_b0vOfV,← ha,← show v = b0vOfV n p.2 from rfl]
    rw [hpaper,hsI,div_div_div_cancel_right₀ hJ.ne',
      Real.log_div hsp.ne' hJ.ne']
    change J * Real.exp _ = _
    rw [show (1-ε)^2*Real.log (Ω2 p/s p)+(Real.log (s p)-Real.log J)+ε*(2-ε)*Real.log 2 =
      ((1-ε)^2*Real.log (Ω2 p/s p)+Real.log (s p)+ε*(2-ε)*Real.log 2)-Real.log J by ring,
      Real.exp_sub,Real.exp_log hJ]
    field_simp
  · have hE : p ∈ regionExt uIn V0 := ⟨hpD.1,hpD.2.1,le_of_not_gt hV,hpD.2.2.2⟩
    have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 :=
      fun q hq => ⟨hq.1,hq.2.1,(b0Vchart_neg hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
    refine ⟨?_,?_⟩
    · change 0 < partialV (b0P n uIn V0) r p
      rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) hE
        (hs.2.2.2.1.differentiableOn (by norm_num) p hpD)]
      exact (hExt p hE).2.trans_le (hExt p hE).1
    · intro ha
      rw [bnc09PhysicalConeLapse,ite_eq_right hV,← ha,Prod.mk.eta]

/-- Graph nodes BNCD-THM and BNC-08#step-5 (BNCD-CLOSE §3.6): bound all tangential jets through order
three of the literal Def. 6.1 radius, scalar and log-lapse data in the
fixed BNC-01 chart, on every retained outgoing cone.
The estimate includes the negative strip, the junction at zero, and
the exterior. The compact domain and the constant precede all cutoffs. -/
theorem bncdTU_full_common_cone_jets {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u,b0VGamma n u)=0 ∧
        φbg (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ/4*|p.1|^(b0c n^2+2)) :
    let H := bnc01CommonCoordinate n (uEps εa/4)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε ∈ Icc εa εb, ∀ W ∈ Icc (0:ℝ) V0,
        let J := Icc (b0VGamma n (uEps ε)) W
        let I := Icc (uEps ε) (H W)
        let G := Function.invFunOn H J
        let f := fun ξ => Real.log (derivWithin G I ξ *
          bnc09PhysicalConeLapse n uIn V0 ε Ω2 rbg (G ξ))
        let rD := fun ξ => rbg (uEps ε,G ξ)
        let φD := fun ξ => (1-ε)*φbg (uEps ε,G ξ)
        ContDiffOn ℝ 3 f I ∧ ContDiffOn ℝ 4 rD I ∧ ContDiffOn ℝ 3 φD I ∧
          ∀ k : ℕ, k ≤ 3 → ∀ ξ ∈ I,
            |iteratedDerivWithin k rD I ξ| + |iteratedDerivWithin k φD I ξ| +
              |iteratedDerivWithin k f I ξ| ≤ C := by
  intro H
  let vStar := uEps εa/4
  let a := uEps εa
  let L := b0VGamma n uIn
  let J := Icc L V0
  let I := Icc uIn (H V0)
  let G := Function.invFunOn H J
  let S := bnc04Domain uIn a (H V0)
  let F := fun p : ℝ × ℝ => (p.1,G p.2)
  let D := b0P n uIn V0
  let s := partialV D rbg
  obtain ⟨hea,_⟩ := bnc0901S_compact_upper hab hJ
  have hneg : a < 0 := uEps_neg hea
  have hStar : vStar < 0 := by dsimp [vStar]; linarith
  have hca : a ≤ vStar := by dsimp [vStar,a] at *; linarith
  have hstart : uIn < a := by
    obtain ⟨hp,hl,_,_⟩ := bnc0903_reference_interval (q := b0c n) hΛ hab hJ huIn hu1
      (show εa ∈ Icc εa εb from ⟨le_rfl,hab⟩)
    dsimp [a]
    linarith
  have hn1 : 1 ≤ n := by omega
  have hMono := (bnc01_common_smooth hn1 hStar).2.1
  have hStart : H L = uIn := bnc01_common_centre hn1 hStar (hstart.le.trans hca)
  have hA : H (b0VGamma n a) = a := bnc01_common_centre hn1 hStar hca
  have hLV : L < V0 := (b0Vchart_neg huIn).trans hV0
  have hd : IsIncrDiffeoOn 4 H G J I := by
    have h := (bnc01_common_compact_charts hn1 hStar hLV).1
    change IsIncrDiffeoOn 4 H G J (Icc (H L) (H V0)) at h
    rwa [hStart] at h
  have hTop : a < H V0 := by
    rw [← hA]
    exact hMono ((b0Vchart_neg hneg).trans hV0)
  have hSI : MapsTo Prod.snd S I := fun p hp => ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
  have hFD : MapsTo F S D := by
    intro p hp
    have hpI := hSI hp
    have hp0 := hp.2.1.trans_lt hneg
    have hcp : H (b0VGamma n p.1) = p.1 :=
      bnc01_common_centre hn1 hStar (hp.2.1.trans hca)
    refine ⟨hp.1,hp0,?_,(hd.mapsTo_inv hpI).2⟩
    apply hMono.le_iff_le.mp
    change H (b0VGamma n p.1) ≤ H (G p.2)
    rw [hcp,hd.rightInvOn hpI]
    exact hp.2.2.1
  have hG := hd.contDiffOn_inv
  have hF : ContDiffOn ℝ 4 F S :=
    contDiff_fst.contDiffOn.prodMk (hG.comp contDiff_snd.contDiffOn hSI)
  have hm := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hbg
  have old (p : ℝ × ℝ) (hp : p ∈ D) (ε : ℝ) := physicalConeLapse_oldV
    (ε := ε) hn huIn hV0 hbg.1 (fun q hq => (hm q hq).2.1) hExterior hp
  have hSlope (p : ℝ × ℝ) (hp : p ∈ D) : 0 < s p := (old p hp εa).1
  have hOmega (p : ℝ × ℝ) (hp : p ∈ D) : 0 < Ω2 p := hbg.1.2.2.2.2.2.1 p hp
  let g := fun p => Real.log (Ω2 (F p) / s (F p))
  let l := fun p => Real.log (s (F p))
  let j := fun p : ℝ × ℝ => Real.log (derivWithin G I p.2)
  have cs : ContDiffOn ℝ 3 s D := DoubleNull.contDiffOn_partialV (n := 3)
    hbg.1.2.2.2.1 hbg.1.2.1
  have cg : ContDiffOn ℝ 3 g S :=
    (((hbg.1.2.2.1.div cs (fun p hp => (hSlope p hp).ne')).log
      (fun p hp => (div_pos (hOmega p hp) (hSlope p hp)).ne')).comp
      (hF.of_le (by norm_num)) hFD)
  have cl : ContDiffOn ℝ 3 l S :=
    (cs.log (fun p hp => (hSlope p hp).ne')).comp (hF.of_le (by norm_num)) hFD
  have cj : ContDiffOn ℝ 3 j S :=
    (((hG.derivWithin hd.symm.uniqueDiffOn (by norm_num)).log
      (fun x hx => (hd.symm.derivWithin_pos (by norm_num) hx).ne')).comp
      contDiff_snd.contDiffOn hSI)
  have hSD : UniqueDiffOn ℝ S := LocRi191.gtContU_uniqueDiff_kM hstart hTop
  have hSK : IsCompact S := Geom.isCompact_kM _ _ _
  let rC := rbg ∘ F
  let φC := φbg ∘ F
  have cr : ContDiffOn ℝ 4 rC S := hbg.1.2.2.2.1.comp hF hFD
  have cp : ContDiffOn ℝ 3 φC S := hbg.1.2.2.2.2.1.comp (hF.of_le (by norm_num)) hFD
  have bound {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 3 w S) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, k ≤ 3 → ∀ p ∈ S, |((partialV S)^[k] w) p| ≤ B := by
    have h (k : Fin 4) : ∃ B : ℝ, ∀ p ∈ S, |((partialV S)^[k.val] w) p| ≤ B := by
      have hk : k.val ≤ 3 := by omega
      simpa only [Real.norm_eq_abs] using hSK.exists_bound_of_continuousOn
        (Calc.contDiffOn_iterate_partialV hSD k.val 0 (hw.of_le (by simp only [zero_add]; exact_mod_cast hk))).continuousOn
    choose B hB using h
    refine ⟨∑ k : Fin 4, max (B k) 0,by positivity,?_⟩
    intro k hk p hp
    let i : Fin 4 := ⟨k,by omega⟩
    have hi : max (B i) 0 ≤ ∑ k : Fin 4, max (B k) 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    exact (hB i p hp).trans ((le_max_left _ _).trans hi)
  obtain ⟨Bg,hBg0,hBg⟩ := bound cg
  obtain ⟨Bl,hBl0,hBl⟩ := bound cl
  obtain ⟨Bj,hBj0,hBj⟩ := bound cj
  obtain ⟨Br,hBr0,hBr⟩ := bound (cr.of_le (by norm_num))
  obtain ⟨Bp,hBp0,hBp⟩ := bound cp
  refine ⟨Br+Bp+(Bg+Bl+Bj+Real.log 2),by positivity,?_⟩
  intro ε hε W hW Jε Iε Gε f rD φD
  have he := (hJ hε).1
  have he1 := hε.2.trans_lt (bnc0901S_compact_upper hab hJ).2
  let c := uEps ε
  have hc : c ≤ a := bn01_strictAntiOn.antitoneOn hea he hε.1
  have hc0 : c < 0 := uEps_neg he
  obtain ⟨hp,hl,_,_⟩ := bnc0903_reference_interval (q := b0c n) hΛ hab hJ huIn hu1 hε
  have hAc : uIn < c := by dsimp [c]; linarith
  have hC : H (b0VGamma n c) = c := bnc01_common_centre hn1 hStar (hc.trans hca)
  have hCW : b0VGamma n c < W := (b0Vchart_neg hc0).trans_le hW.1
  have hdε : IsIncrDiffeoOn 4 H Gε Jε Iε := by
    have h := (bnc01_common_compact_charts hn1 hStar hCW).1
    change IsIncrDiffeoOn 4 H Gε Jε (Icc (H (b0VGamma n c)) (H W)) at h
    rwa [hC] at h
  have hsubI : Iε ⊆ I := Icc_subset_Icc hAc.le (hMono.monotone hW.2)
  have hGeq : EqOn Gε G Iε := fun x hx =>
    hMono.injective ((hdε.rightInvOn hx).trans (hd.rightInvOn (hsubI hx)).symm)
  have hDGeq (x : ℝ) (hx : x ∈ Iε) :
      derivWithin Gε Iε x = derivWithin G I x := by
    rw [derivWithin_congr hGeq (hGeq hx)]
    exact ((hG.differentiableOn (by norm_num) x (hsubI hx)).hasDerivWithinAt.mono
      hsubI).derivWithin (hdε.symm.uniqueDiffOn x hx)
  have hline : MapsTo (fun x : ℝ => (c,x)) Iε S := fun x hx =>
    ⟨hAc.le,hc,hx.1,hx.2.trans (hMono.monotone hW.2)⟩
  have heq : EqOn f
      (fun x => (1-ε)^2*g (c,x)+l (c,x)+j (c,x)+ε*(2-ε)*Real.log 2) Iε := by
    intro x hx
    have hpS := hline hx
    have hpD := hFD hpS
    have hjj := hd.symm.derivWithin_pos (by norm_num) (hsubI hx)
    change Real.log (derivWithin Gε Iε x * bnc09PhysicalConeLapse n uIn V0 ε Ω2 rbg (Gε x)) = _
    rw [hDGeq x hx,hGeq hx]
    have he := (old (F (c,x)) hpD ε).2 rfl
    change bnc09PhysicalConeLapse n uIn V0 ε Ω2 rbg (G x) = _ at he
    rw [he,Real.log_mul hjj.ne' (Real.exp_pos _).ne',Real.log_exp]
    dsimp [g,l,j]
    ring
  have hcLine {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 3 w S) :
      ContDiffOn ℝ 3 (fun x => w (c,x)) Iε := hw.comp (by fun_prop) hline
  let gε := fun x => (1-ε)^2*g (c,x)
  let lε := fun x => l (c,x)
  let jε := fun x => j (c,x)
  have cG : ContDiffOn ℝ 3 gε Iε := contDiffOn_const.mul (hcLine cg)
  have cL := hcLine cl
  have cJ := hcLine cj
  have hEr : EqOn rD (fun x => rC (c,x)) Iε := by
    intro x hx
    change rbg (c,Gε x) = rbg (c,G x)
    rw [hGeq hx]
  have hEp : EqOn φD (fun x => (1-ε)*φC (c,x)) Iε := by
    intro x hx
    change (1-ε)*φbg (c,Gε x) = (1-ε)*φbg (c,G x)
    rw [hGeq hx]
  refine ⟨((cG.add cL |>.add cJ).add contDiffOn_const).congr heq,
    (cr.comp (by fun_prop) hline).congr hEr,
    (contDiffOn_const.mul (hcLine cp)).congr hEp,?_⟩
  intro k hk x hx
  have hI := hdε.symm.uniqueDiffOn
  have hjet {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 3 w S) :
      iteratedDerivWithin k (fun y => w (c,y)) Iε x = ((partialV S)^[k] w) (c,x) :=
    Prio9.bn06_null_line_jets hSD hI c hline k (hw.of_le (by exact_mod_cast hk)) x hx
  have eG : iteratedDerivWithin k gε Iε x =
      (1-ε)^2*((partialV S)^[k] g) (c,x) := by
    dsimp [gε]
    rw [iteratedDerivWithin_const_mul_field,hjet cg]
  have rBound : |iteratedDerivWithin k rD Iε x| ≤ Br := by
    rw [iteratedDerivWithin_congr hEr hx,hjet (cr.of_le (by norm_num))]
    exact hBr k hk _ (hline hx)
  have pBound : |iteratedDerivWithin k φD Iε x| ≤ Bp := by
    rw [iteratedDerivWithin_congr hEp hx,iteratedDerivWithin_const_mul_field,hjet cp,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr he1.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hBp k hk _ (hline hx))
  refine add_le_add (add_le_add rBound pBound) ?_
  let b := ε*(2-ε)*Real.log 2
  have bBound : |iteratedDerivWithin k (fun _ : ℝ => b) Iε x| ≤ Real.log 2 := by
    by_cases hk0 : k = 0
    · subst k
      change |b| ≤ Real.log 2
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg he.le (by linarith)) hlog)]
      exact mul_le_of_le_one_left hlog (by nlinarith [sq_nonneg (1-ε)])
    · rw [iteratedDerivWithin_const,ite_eq_right hk0,abs_zero]
      exact Real.log_nonneg (by norm_num)
  rw [iteratedDerivWithin_congr heq hx]
  change |iteratedDerivWithin k (fun y => (gε y+lε y+jε y)+b) Iε x| ≤ _
  have kG : ContDiffWithinAt ℝ k gε Iε x := (cG.of_le (by exact_mod_cast hk)).contDiffWithinAt hx
  have kL : ContDiffWithinAt ℝ k lε Iε x := (cL.of_le (by exact_mod_cast hk)).contDiffWithinAt hx
  have kJ : ContDiffWithinAt ℝ k jε Iε x := (cJ.of_le (by exact_mod_cast hk)).contDiffWithinAt hx
  rw [iteratedDerivWithin_fun_add hx hI ((kG.add kL).add kJ) contDiffWithinAt_const,
    iteratedDerivWithin_fun_add hx hI (kG.add kL) kJ,
    iteratedDerivWithin_fun_add hx hI kG kL,eG,hjet cl,hjet cj]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) bBound)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg (1-ε))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [mul_pos he (sub_pos.mpr he1)])).trans
      (hBg k hk _ (hline hx))
  · exact hBl k hk _ (hline hx)
  · exact hBj k hk _ (hline hx)

end CriticalCollapse.BnChainC
