module

public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.Skel.RIIE1_D2SHARP
public import CriticalCollapse.Proofs.CondRIIE1_BD.Geometry
public import CriticalCollapse.Proofs.CondRIIE1_BD.Background
public import CriticalCollapse.Proofs.CondRIIE1_BD.Transport
public import CriticalCollapse.Proofs.CondRIIE1_BD.Operators
public import CriticalCollapse.Proofs.CondRIIE1_BD.Weights
public import CriticalCollapse.Proofs.O2Chain.BoundaryCurve

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294 Gt36 BdBondi RiiEps BondiDifference

set_option autoImplicit false
/-- The six Bondi difference families at matched chart labels on the first strip. -/
theorem RIIE1_BD_of_skel (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R)
    (h_O2_BOOT : Skel.O2_BOOT) (h_O2_D2 : Skel.O2_D2)
    (h_RIIE1_D2SHARP : Skel.RIIE1_D2SHARP) : Skel.RIIE1_BD := by
  intro n hn Λ hΛ c α
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have haEq : c^2 = 1-1/(2*(n:ℝ)) := b0Par_c_sq n hn
  have ha := (b0Par_c_sq_mem n hn).1.1
  have ha1 := (b0Par_c_sq_mem n hn).1.2.le
  have hα : α = c^2*(c^2+1) := rfl
  obtain ⟨ηP,hηP,hηPa,_⟩ := h_IIF_PHI n hn Λ hΛ
  obtain ⟨ηR,hηR,_,_⟩ := h_IIF_R n hn Λ hΛ
  obtain ⟨ηB,hηB,_,_⟩ := h_O2_BOOT n hn Λ hΛ
  obtain ⟨ηD,hηD,_,_⟩ := h_O2_D2 n hn
  obtain ⟨ηQ,hηQ,_,_⟩ := h_RIIE1_D2SHARP n hn Λ hΛ
  let η₀ := min ηP (min ηR (min ηB (min ηD (min ηQ (1/100)))))
  refine ⟨η₀,lt_min hηP (lt_min hηR (lt_min hηB (lt_min hηD (lt_min hηQ (by norm_num))))),
    (min_le_left _ _).trans hηPa,?_⟩
  intro η hη θ B hB
  have hηpos : 0 < η := hη.1
  have hη1 : η ≤ 1/100 := hη.2.trans (by dsimp [η₀]; simp)
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have ht : θ ≤ 1/4 := by
    dsimp only [θ]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  obtain ⟨Kw,hKw,H,hH,Ug,hUg,hUgHalf,hgeom⟩ := strip_geometry n hn Λ hΛ
  obtain ⟨Ub,hUb,Eb,hEb,Ab,hAb,hback⟩ := backgroundOutgoingRadius n hn Λ hΛ
  obtain ⟨lo,hlo,_,_,hcurve⟩ := o2RiL1_matchingComparability n hn c Λ hΛ haEq
  obtain ⟨J,hJ,hIIF⟩ := first_strip_iif_to_bondi_weights n hn η (B+2) hη.1 (by positivity)
  let B₀ := 1+B
  have hB₀ : 1 ≤ B₀ := by dsimp [B₀]; linarith
  have hBB₀ : B ≤ B₀ := by dsimp [B₀]; linarith
  obtain ⟨M,hM,L,hL,hlogs⟩ := first_strip_bondi_weights_of_bootstrap_logs n Λ η B₀ hη.1 hB₀
  let k := (lo^(((n:ℝ)-1)/(2*(n:ℝ))))⁻¹
  let A := B + B*θ⁻¹^2
  let Wcoeff := B*(1+k) + B*θ⁻¹^2*(k+H)
  let Tr := Real.sqrt B*Wcoeff
  let Mr := Real.exp M*Ab
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hTr : 0 ≤ Tr := by dsimp [Tr,Wcoeff]; positivity
  have hMr : 0 ≤ Mr := by dsimp [Mr]; positivity
  obtain ⟨Cs,hCs,hscalar⟩ := outgoingScalarSize (n := (n:ℝ)) (sq_nonneg c) hB hMr hA hTr
  let C := 1+B+J+L+B^2+Cs*(B*Real.exp M)
  have hC : 1 ≤ C := by dsimp [C]; linarith [sq_nonneg B, Real.exp_pos M,
    show 0 ≤ Cs*(B*Real.exp M) by positivity]
  have hBC : B ≤ C := by dsimp [C]; linarith [sq_nonneg B,show 0 ≤ Cs*(B*Real.exp M) by positivity]
  have hJC : J ≤ C := by dsimp [C]; linarith [sq_nonneg B,show 0 ≤ Cs*(B*Real.exp M) by positivity]
  have hLC : L ≤ C := by dsimp [C]; linarith [sq_nonneg B,show 0 ≤ Cs*(B*Real.exp M) by positivity]
  have hC₂ : B^2 ≤ C := by dsimp [C]; linarith [show 0 ≤ Cs*(B*Real.exp M) by positivity]
  have hCsC : Cs*(B*Real.exp M) ≤ C := by dsimp [C]; linarith [sq_nonneg B]
  obtain ⟨F,hF,hpair⟩ := first_strip_bondi_pair_bounds_of_log_bound n Λ η C Kw M hn hC hKw hη.1.le hη1
  let U := min Ug Ub
  let E := min (1/(200*(n:ℝ)^2)) (min (1/16) Eb)
  refine ⟨F,hF,U,lt_min hUg hUb,E,lt_min (by positivity) (lt_min (by norm_num) hEb),min_le_left _ _,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε hε cε S T DB Ω r φ D Ωε rε φε hSD hsole
  intro γ γε V dv dvε ℓ X Y inv R Φ scaled P Q δm γbar γbarε Dr Drε N Nε Δ₂
  intro hsize hdiff _ hsharp
  have hεpos : 0 < ε := hε.1
  have huG : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1, hu.2⟩
  have huB : uIn ∈ Ico (-Ub) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1, hu.2⟩
  have hu1 : -1 ≤ uIn := by linarith [huG.1,hUgHalf]
  have he16 : ε < 1/16 := hε.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he1 : ε < 1 := he16.trans (by norm_num)
  have heB : ε ≤ Eb := hε.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heG : ε ∈ Ioo 0 (min (1/16) (eps1 uIn)) :=
    ⟨hε.1,lt_min he16 (hε.2.trans_le (min_le_right _ _))⟩
  obtain ⟨hSB,hS,hcl,hT,hMap,hNeg,hgeomP⟩ := hgeom uIn huG ε heG
  have hSrc : RiiEps.firstStripSourceDomain n Λ uIn ε = T :=
    first_strip_source_eq_image (by omega : 1 ≤ n) hΛ
  have hBack := hback uIn huB V₀ hV₀ Ωb rb φb hsol hcenter ε ⟨hε.1,heB⟩
  have hsolB : IsDoubleNullSolution 3 Λ DB Ω r φ :=
    (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1
  have hm : 0 < RrChainC.firstStripIndex c ε :=
    (o2C2w_logChartRatio n hn c ε haEq hε.1.le he1.le).1
  have hcε : cε ≠ 0 := (mul_pos (sub_pos.mpr he1) (b0Par_c_pos n hn)).ne'
  have hceJac (p : ℝ × ℝ) (hp : p ∈ S) :
      0 < 2*RrChainC.firstStripIndex c ε*|p.2|^(cε^2) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (hgeomP p hp).1.ne) _)
  have hJac (p : ℝ × ℝ) (hp : p ∈ S) : 0 < 2*(n:ℝ)*|p.2|^(c^2) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (hgeomP p hp).1.ne) _)
  have hv (p) (hp : p ∈ S) : 0 < partialV DB r p :=
    (mul_pos_iff_of_pos_left (hJac p hp)).1 (hsize p hp).2.2.2.2.1
  have hve (p) (hp : p ∈ S) : 0 < partialV D rε p :=
    (mul_pos_iff_of_pos_left (hceJac p hp)).1 (hsize p hp).2.2.2.2.2.1
  have hΓe (p) (hp : p ∈ S) : 0 < γε p := div_pos (hsole.2.2.2.2.2.1 p (hSD hp)) (hve p hp)
  have hlogRadius (p) (hp : p ∈ S) : Real.log (dvε rε p / dv r p) = δm p :=
    Real.log_div (hsize p hp).2.2.2.2.2.1.ne' (hsize p hp).2.2.2.2.1.ne'
  have hlogRows (p : ℝ × ℝ) (hp : p ∈ S) :
      |γε p-γ p| ≤ L*ε*|p.1|^(-2-η) ∧ |γε p| ≤ L*|p.1|^(-(2:ℝ)) ∧
      |Real.log (dvε rε p/dv r p)| ≤ M ∧
      |Real.log (dvε rε p/dv r p)| ≤ L*ε*|p.1|^(-η) := by
    obtain ⟨_,hz,_,hx,hx1,_,_,_,_⟩ := hgeomP p hp
    obtain ⟨_,_,_,_,_,_,_,hg,hgs,_,_,_,_,_,hlg,hlm⟩ := hsize p hp
    have heq : ℓ |p.1| = 1+|Real.log (|p.1|)| := by
      dsimp only [ℓ]
      rw [one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos hx.le hx1)]
    have hWiden : B*ε*ℓ |p.1| ≤ B₀*ε*ℓ |p.1| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB₀ hε.1.le)
        (by rw [heq]; positivity)
    have hγSize : |γ p| ≤ B₀*|(toUV n p).1|^(-(2:ℝ)) := by
      change |γ p| ≤ B₀*|p.1|^(-(2:ℝ))
      rw [abs_of_pos hg]
      exact hgs.trans (mul_le_mul_of_nonneg_right hBB₀ (by positivity))
    have hγLog : |Real.log (γε p/γ p)| ≤ B₀*ε*(1+|Real.log (|(toUV n p).1|)|) := by
      change _ ≤ B₀*ε*(1+|Real.log (|p.1|)|)
      rw [← heq]
      exact hlg.trans hWiden
    have hrLog : |Real.log (dvε rε p/dv r p)| ≤ B₀*ε*(1+|Real.log (|(toUV n p).1|)|) := by
      change _ ≤ B₀*ε*(1+|Real.log (|p.1|)|)
      rw [hlogRadius p hp,← heq]
      exact hlm.trans hWiden
    exact hlogs ε uIn hε.1 he1.le hu1 (toUV n p) (hSrc.symm ▸ hz)
      (γε p) (γ p) (dvε rε p) (dv r p) (hΓe p hp) hg hγSize hγLog hrLog
  have hPrimary (p) (hp : p ∈ S) :
      let x := |p.1|
      |rε p-r p| ≤ B*θ⁻¹*ε*x^(c^2+2-θ) ∧
      |partialU D rε p-partialU DB r p| ≤ B*θ⁻¹*ε*x^(2-θ) ∧
      |Nε p-(1-ε)*N p| ≤ B*θ⁻¹^2*ε*x^((c^2-1)/2-2*θ) ∧
      |dvε φε p-(1-ε)*dv φ p| ≤ B*θ⁻¹^2*ε*
        (x^(c^2+1-2*θ)+ℓ (V p)*(V p)^((n:ℝ)-1)*x^(-(1/2:ℝ))) := by
    let z := toUV n p
    obtain ⟨hpv,hz,hinv,_,_,_,_,_,_⟩ := hgeomP p hp
    have hmap₁ : MapsTo (Eiib299.chartW n) T DB := by
      rw [chartW_eq]; exact hMap.mono_right hSB
    have hmap₂ : MapsTo (Eiib299.chartW n) T D := by
      rw [chartW_eq]; exact hMap.mono_right hSD
    have hi : Eiib299.chartW n z = p := by rwa [chartW_eq]
    change inv z = p at hinv
    have hrEq : EqOn (r ∘ inv) rb T := by
      rintro _ ⟨q,hq,rfl⟩
      change r (inv (toUV n q)) = rb (toUV n q)
      rw [show inv (toUV n q) = q from (hgeomP q hq).2.2.1] <;> rfl
    have hpEq : EqOn (((fun q => (1-ε)*φ q) : ℝ × ℝ → ℝ) ∘ inv) scaled T := by
      rintro _ ⟨q,hq,rfl⟩
      change (1-ε)*φ (inv (toUV n q)) = (1-ε)*φb (toUV n q)
      rw [show inv (toUV n q) = q from (hgeomP q hq).2.2.1] <;> rfl
    have hrParts := pairedPartials (ε := ε) hn hT hNeg
      (hsolB.2.2.2.1.differentiableOn (by norm_num)) (hsole.2.2.2.1.differentiableOn (by norm_num))
      hmap₁ hmap₂ hz hpv hi
    have hpParts := pairedPartials (ε := ε) hn hT hNeg
      ((hsolB.2.2.2.2.1.differentiableOn (by norm_num)).const_mul (1-ε))
      (hsole.2.2.2.2.1.differentiableOn (by norm_num)) hmap₁ hmap₂ hz hpv hi
    have hrPart := hrParts.1
    rw [chartW_eq] at hrPart
    change differenceU T R (r ∘ inv) z = _ at hrPart
    unfold differenceU at hrPart
    rw [Calc.partialU_congr hrEq hz] at hrPart
    have hpU := hpParts.1
    have hpV := hpParts.2
    rw [chartW_eq] at hpU hpV
    change differenceU T Φ ((fun q => (1-ε)*φ q) ∘ inv) z = _ at hpU
    change differenceV T n ε Φ ((fun q => (1-ε)*φ q) ∘ inv) z = _ at hpV
    unfold differenceU at hpU
    unfold differenceV at hpV
    rw [Calc.partialU_congr hpEq hz] at hpU
    rw [Calc.partialV_congr hpEq hz] at hpV
    have huScale := GT03.partialU_const_mul (1-ε) (hsolB.2.1 p (hSB hp))
      (hsolB.2.2.2.2.1.differentiableOn (by norm_num) p (hSB hp))
    have hvScale : dv (fun q => (1-ε)*φ q) p = (1-ε)*dv φ p := by
      unfold dv chartVPartial
      rw [GT03.partialV_const_mul (1-ε) (hsolB.2.1 p (hSB hp))
        (hsolB.2.2.2.2.1.differentiableOn (by norm_num) p (hSB hp))]
      ring
    have hz₁ : z.1 = p.1 := rfl
    have hz₂ : |z.2| = V p := rfl
    change partialU T R z-partialU T rb z = _ at hrPart
    change partialU T Φ z-partialU T scaled z = _ at hpU
    change vEpsFactor n ε z.2*partialV T Φ z-partialV T scaled z =
      dvε φε p-dv (fun q => (1-ε)*φ q) p at hpV
    obtain ⟨h0,h1,_,hq,hp'⟩ := hdiff z hz
    unfold differenceU at h1
    unfold Q differenceU at hq
    unfold P differenceV at hp'
    rw [hrPart,hz₁] at h1
    rw [hpU,huScale,hz₁] at hq
    rw [hpV,hvScale,hz₁,hz₂] at hp'
    refine ⟨?_,h1,hq,hp'⟩
    simpa only [R,Function.comp_apply,hinv,hz₁,show rb z = r p from rfl] using h0
  have hRu (p) (hp : p ∈ S) : |Nε p| ≤ A*|p.1|^(-(1:ℝ)) := by
    obtain ⟨_,_,_,hx,hx1,_,_,_,_⟩ := hgeomP p hp
    have hN := (hsize p hp).2.2.2.2.2.2.2.2.2.2.2.1
    have hD := (hPrimary p hp).2.2.1
    have hP := Real.rpow_le_rpow_of_exponent_ge hx hx1
      (by nlinarith only [ha,ht] : -(1:ℝ) ≤ (c^2-1)/2-2*θ)
    have hx' := Real.rpow_nonneg (abs_nonneg p.1) (-(1:ℝ))
    have hs : |(1-ε)*N p| ≤ B*|p.1|^(-(1:ℝ)) := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he1.le)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hε.1])).trans hN
    calc
      _ ≤ |Nε p-(1-ε)*N p| + |(1-ε)*N p| := by
        simpa only [sub_add_cancel] using abs_add_le (Nε p-(1-ε)*N p) ((1-ε)*N p)
      _ ≤ B*θ⁻¹^2*|p.1|^(-(1:ℝ)) + B*|p.1|^(-(1:ℝ)) := by
        apply add_le_add _ hs
        exact hD.trans (mul_le_mul (mul_le_of_le_one_right (by positivity) he1.le)
          hP (by positivity) (by positivity))
      _ = _ := by dsimp only [A]; ring
  have hRadiusE (p : ℝ × ℝ) (hp : p ∈ S) :
      dvε rε p ≤ Real.exp M*dv r p ∧ dv r p ≤ Real.exp M*dvε rε p :=
    chartRadiusCompare (hsize p hp).2.2.2.2.2.1 (hsize p hp).2.2.2.2.1
      (hlogRows p hp).2.2.1
  have hOutgoing (p) (hp : p ∈ S) : |dvε φε p| ≤
      Cs*((V p)^((n:ℝ)-1)*|p.1|^(-(1/2:ℝ))+|p.1|^(c^2+1)) := by
    obtain ⟨hpv,_,_,hx,hx1,hy,hy1,_,_⟩ := hgeomP p hp
    let b := uCurve cε Λ p.2
    let W := V p
    obtain ⟨hub,hb,hbp,hcurveEq,hseg⟩ := matchingRay hΛ hε.1 hcε hp hpv
    obtain ⟨_,_,_,hb0,hb1,_,_,_,hbell⟩ := hgeomP (b,p.2) hbp
    have hcurve₀ := (hcurve ε ⟨hε.1,he16.le.trans (by norm_num)⟩ b hb hbp.1.2.1 hb1).1
    change lo*|b|^(c^2+2) ≤ |vCurve cε Λ b| at hcurve₀
    rw [hcurveEq,← chart_power hn p.2] at hcurve₀
    have hmatch := matchingScalarWeight hnR (sq_nonneg c) ht hlo hb0 hb1 hy hcurve₀
    change |b|^(c^2+1-2*θ) ≤ k*W^((n:ℝ)-1)*|b|^(-(1/2:ℝ)) at hmatch
    let w := W^((n:ℝ)-1)*|b|^(-(1/2:ℝ))
    have hw : 0 ≤ w := by dsimp [w,W,V]; positivity
    have hmatch' : |b|^(c^2+1) ≤ k*w :=
      (Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (by linarith [hθ.le] : c^2+1-2*θ ≤ c^2+1)).trans
        (hmatch.trans_eq (by dsimp only [w]; ring))
    have hPv := (hPrimary (b,p.2) hbp).2.2.2
    have hPv' : |dvε φε (b,p.2)-(1-ε)*dv φ (b,p.2)| ≤ B*θ⁻¹^2*(k+H)*w := by
      apply hPv.trans
      change B*θ⁻¹^2*ε*(|b|^(c^2+1-2*θ)+ℓ W*W^((n:ℝ)-1)*|b|^(-(1/2:ℝ))) ≤ _
      rw [mul_assoc (ℓ W)]
      change B*θ⁻¹^2*ε*(|b|^(c^2+1-2*θ)+ℓ W*w) ≤ _
      have hh : ε*|b|^(c^2+1-2*θ) ≤ k*w :=
        (mul_le_of_le_one_left (by positivity) he1.le).trans (hmatch.trans_eq (by dsimp only [w]; ring))
      have hl : ε*ℓ W ≤ H := hbell
      have hadd := add_le_add hh (mul_le_mul_of_nonneg_right hl hw)
      calc
        _ = (B*θ⁻¹^2)*(ε*|b|^(c^2+1-2*θ)+(ε*ℓ W)*w) := by ring
        _ ≤ (B*θ⁻¹^2)*(k*w+H*w) := mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = _ := by ring
    have hφsize := (hsize (b,p.2) hbp).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hφ' : |(1-ε)*dv φ (b,p.2)| ≤ B*(1+k)*w := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he1.le)]
      calc
        _ ≤ |dv φ (b,p.2)| := mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hε.1])
        _ ≤ B*(w+|b|^(c^2+1)) := hφsize
        _ ≤ B*(w+k*w) := mul_le_mul_of_nonneg_left (add_le_add (le_refl w) hmatch') hB.le
        _ = _ := by ring
    have htrace' : |dvε φε (b,p.2)| ≤ Wcoeff*w := by
      calc
        _ ≤ |dvε φε (b,p.2)-(1-ε)*dv φ (b,p.2)| + |(1-ε)*dv φ (b,p.2)| := by
          simpa only [sub_add_cancel] using
            abs_add_le (dvε φε (b,p.2)-(1-ε)*dv φ (b,p.2)) ((1-ε)*dv φ (b,p.2))
        _ ≤ _ := (add_le_add hPv' hφ').trans_eq (by dsimp only [Wcoeff]; ring)
    have htrace : |Real.sqrt (rε (b,p.2))*dvε φε (b,p.2)| ≤ Tr*W^((n:ℝ)-1) := by
      have hs := Real.sqrt_le_sqrt (hsize (b,p.2) hbp).2.2.2.1
      change Real.sqrt (rε (b,p.2)) ≤ Real.sqrt (B*|b|) at hs
      rw [Real.sqrt_mul hB.le] at hs
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (mul_le_mul hs htrace' (abs_nonneg _) (by positivity)).trans_eq
      dsimp only [Tr,w]
      rw [Real.sqrt_eq_rpow |b|,Real.rpow_neg hb0.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hb0 (1/2:ℝ))]
    have hwidth : W^(n:ℝ)*|b|^(-(1/2:ℝ)) ≤ 1 := by
      have hvb : |p.2| ≤ |b| := by
        rw [abs_of_neg hpv,abs_of_neg hb]
        exact neg_le_neg (hSB hbp).2.1
      have hf : W^(n:ℝ) = |p.2|^(1/2:ℝ) := by
        have hh := chart_power hn p.2
        change W^(2*(n:ℝ)) = _ at hh
        rw [← hh,← Real.rpow_mul hy.le]
        congr 1
        ring
      rw [hf,Real.rpow_neg hb0.le,← div_eq_mul_inv,div_le_one (Real.rpow_pos_of_pos hb0 _)]
      exact Real.rpow_le_rpow (abs_nonneg _) hvb (by norm_num)
    exact hscalar (LocRi191.gtContU_solution_two hsole) hm hpv hy hub hb hwidth
      (fun t ht' => hSD (hseg t ht')) (fun t ht' => by
        have hs := hseg t ht'
        have hUpper := (hRadiusE (t,p.2) hs).1.trans
          (mul_le_mul_of_nonneg_left (hBack (t,p.2) hs (hSB hs)) (Real.exp_pos M).le)
        refine ⟨(hsize _ hs).2.2.1,?_,hRu _ hs⟩
        rw [abs_of_pos (hsize _ hs).2.2.2.2.2.1]
        exact hUpper.trans_eq (by dsimp only [Mr]; ring)) htrace
  intro p hp x error
  obtain ⟨hpv,hz,hinv,hx,hx1,hy,hy1,hwidth,hcap⟩ := hgeomP p hp
  obtain ⟨hr0,hr1,hre0,hre1,hrv,hrve,hrL,hγ0,hγ1,hbar,hbare,hN,hφ,hsecond,_,_⟩ := hsize p hp
  obtain ⟨hrD,huD,hND,hPD⟩ := hPrimary p hp
  obtain ⟨hΓD,hΓE,hlog,hlogD⟩ := hlogRows p hp
  have hℓ' : ℓ (V p) ≤ (1+η)*η⁻¹*(V p)^(-η) := by
    have heq : ℓ (V p) = 1+|Real.log (V p)| := by
      dsimp only [ℓ]; rw [one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos hy.le hy1)]
    rw [heq,show (1+η)*η⁻¹ = 1+1/η by field_simp [hη.1.ne'] <;> ring]
    simpa only [pow_one,Nat.cast_one,mul_one] using logarithmic_power_loss 1 hy hy1 hη.1
  -- The logarithm estimate is a geometric input to the IIF weight conversion.
  have hℓJ : ℓ (V p) ≤ (B+2)*η⁻¹*(V p)^(-η) :=
    hℓ'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hB,hη1]) (by positivity)) (by positivity))
  have hDU : |(-2)*(partialU D rε p-partialU DB r p)| = |γbarε p-γbar p| := by
    congr 1
    simp only [γbarε,γbar,bondiGammabar]
    ring
  have hRadiusLower : x^(c^2+2)/B ≤ dv r p :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB.le).trans hrL
  have hRadiusLowerE : x^(c^2+2)/(B*Real.exp M) ≤ dvε rε p := by
    have h := hRadiusLower.trans (hRadiusE p hp).2
    exact (div_le_iff₀ (by positivity : 0 < B*Real.exp M)).2 (by
      have hh := (div_le_iff₀ hB).1 h
      nlinarith only [hh])
  have hrade : Drε φε p = dvε φε p/dvε rε p := by
    unfold Drε dvε radial chartVPartial
    exact (mul_div_mul_left _ _ (hceJac p hp).ne').symm
  have hrad : Dr φ p = dv φ p/dv r p := by
    unfold Dr dv radial chartVPartial
    exact (mul_div_mul_left _ _ (hJac p hp).ne').symm
  have hpSize := radialSize hx hB hRadiusLower hφ
  have hpSizeE := radialSize hx (by positivity : 0 < B*Real.exp M) hRadiusLowerE (hOutgoing p hp)
  have hAbsR : |r p| ≤ C*x := by
    rw [abs_of_pos ((div_pos hx hB).trans_le hr0)]
    exact hr1.trans (mul_le_mul_of_nonneg_right hBC hx.le)
  have hAbsE : |rε p| ≤ C*x := by
    rw [abs_of_pos ((div_pos hx hB).trans_le hre0)]
    exact hre1.trans (mul_le_mul_of_nonneg_right hBC hx.le)
  have raise {k k' y : ℝ} (h : k ≤ k') (hy : 0 ≤ y) : k*y ≤ k'*y :=
    mul_le_mul_of_nonneg_right h hy
  have raiseE {k k' y : ℝ} (h : k ≤ k') (hy : 0 ≤ y) : k*ε*y ≤ k'*ε*y :=
    raise (raise h hε.1.le) hy
  have hBplus : B ≤ B+2 := by linarith
  have hℓ₀ : 0 ≤ ℓ (V p) := by
    have hl := Real.log_nonneg ((le_div_iff₀ hy).2 (by simpa only [one_mul] using hy1))
    dsimp [ℓ]
    linarith only [hl]
  obtain ⟨hRD,hBD,hND',hPD'⟩ := hIIF x (V p) ε (rε p-r p)
    (partialU D rε p-partialU DB r p) (Nε p-(1-ε)*N p) (dvε φε p-(1-ε)*dv φ p)
    (ℓ (V p)) hx hx1 hy hε.1.le
    (by rw [← haEq]; exact hrD.trans (raise (raise (raise hBplus (by positivity)) hε.1.le) (by positivity)))
    (huD.trans (raise (raise (raise hBplus (by positivity)) hε.1.le) (by positivity)))
    (by rw [← haEq]; exact hND.trans (raise (raise (raise hBplus (by positivity)) hε.1.le) (by positivity)))
    (by rw [← haEq]; exact hPD.trans (raise (raise (raise hBplus (by positivity)) hε.1.le) (by positivity))) hℓJ
  obtain ⟨h0,h1,h2,hb0,hb1,hb2,hp1,hp2,hn0,hn1⟩ := hpair x (V p) ε
    (γε p) (γ p) (rε p) (r p) (Drε φε p) (Dr φ p) (Drε (Drε φε) p) (Dr (Dr φ) p)
    (γbarε p) (γbar p) (Nε p) (N p) (dvε rε p) (dv r p) (dvε φε p) (dv φ p)
    hx hx1 hy hy1 (by simpa only [b0Par_c_sq n hn] using hwidth) hε.1.le he1.le
    (hΓE.trans (raise hLC (by positivity)))
    (by rw [abs_of_pos hγ0]; exact hγ1.trans (raise hBC (by positivity)))
    ((div_le_div_of_nonneg_left hx.le hB hBC).trans hre0)
    ((div_le_div_of_nonneg_left hx.le hB hBC).trans hr0) hAbsE hAbsR
    (by rw [hrade,← haEq]; exact hpSizeE.trans (raise hCsC (by positivity)))
    (by rw [hrad,← haEq]; exact hpSize.trans (raise (by simpa only [pow_two] using hC₂) (by positivity)))
    (hsecond.trans (raise hBC (by positivity))) (hbare.trans hBC) (hbar.trans hBC)
    (hN.trans (raise hBC (by positivity))) (hΓD.trans (raiseE hLC (by positivity)))
    (hRD.trans (raiseE hJC (by positivity)))
    (by rw [hDU] at hBD; exact hBD.trans (raiseE hJC (by positivity)))
    (hND'.trans (raiseE hJC (by positivity)))
    ((hsharp p hp).trans (raiseE hBC (by positivity))) hrve
    (by
      rw [← haEq]
      exact (div_le_div_of_nonneg_left (by positivity) hB hBC).trans hRadiusLower)
    hrade hrad hlog (hlogD.trans (raiseE hLC (by positivity)))
    (hPD'.trans (raise (raiseE hJC (by positivity)) (by positivity)))
  obtain ⟨g1,g2,b1,b2,n1⟩ := ambientOperators hsolB hSB hS hcl hv hp ((div_pos hx hB).trans_le hr0).ne'
  obtain ⟨g1e,g2e,b1e,b2e,n1e⟩ := ambientOperators hsole hSD hS hcl hve hp ((div_pos hx hB).trans_le hre0).ne'
  refine ⟨?_,hb0,?_,?_,?_,?_⟩
  · intro i hi
    interval_cases i
    · change |γε p-γ p| ≤ _
      simpa only [Nat.cast_zero,sub_zero,error,mul_add,mul_assoc,mul_left_comm,mul_comm] using h0
    · change |Drε γε p-Dr γ p| ≤ _
      rw [show Drε γε p = _ from g1e,show Dr γ p = _ from g1]
      simpa only [Nat.cast_one,show (-2:ℝ)-1 = -3 by norm_num,error,mul_add,mul_assoc,mul_left_comm,mul_comm] using h1
    · change |Drε (Drε γε) p-Dr (Dr γ) p| ≤ _
      rw [show Drε (Drε γε) p = _ from g2e,show Dr (Dr γ) p = _ from g2]
      simpa only [Nat.cast_ofNat,show (-2:ℝ)-2 = -4 by norm_num,error,mul_add,mul_assoc,mul_left_comm,mul_comm] using h2
  · intro j hj hj2
    interval_cases j
    · change |Drε γbarε p-Dr γbar p| ≤ _
      rw [show Drε γbarε p = _ from b1e,show Dr γbar p = _ from b1]
      simpa only [Nat.cast_one,error,mul_add,mul_assoc,mul_left_comm,mul_comm] using hb1
    · change |Drε (Drε γbarε) p-Dr (Dr γbar) p| ≤ _
      rw [show Drε (Drε γbarε) p = _ from b2e,show Dr (Dr γbar) p = _ from b2]
      simpa only [Nat.cast_ofNat,error,mul_add,mul_assoc,mul_left_comm,mul_comm] using hb2
  · intro j hj hj2
    interval_cases j
    · change |Drε φε p-(1-ε)*Dr φ p| ≤ _
      simpa only [Nat.cast_one,error,mul_add,mul_assoc,mul_left_comm,mul_comm] using hp1
    · change |Drε (Drε φε) p-(1-ε)*Dr (Dr φ) p| ≤ _
      simpa only [Nat.cast_ofNat,error,mul_add,mul_assoc,mul_left_comm,mul_comm] using hp2
  · rw [hα,haEq]; exact hn0
  · rw [show Drε Nε p = _ from n1e,show Dr N p = _ from n1]
    simpa only [error,mul_add,mul_assoc,mul_left_comm,mul_comm] using hn1

end CriticalCollapse.Cond
