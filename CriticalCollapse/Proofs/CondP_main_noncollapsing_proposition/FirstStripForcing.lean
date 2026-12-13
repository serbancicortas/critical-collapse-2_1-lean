module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripForcingCharts

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem EpsChainB Geom LocRi191 NCData RrChainC Rrx294

set_option autoImplicit false

/-- On the actual first strip the signed physical source has an integrable
outgoing majorant. The loss in its incoming exponent is strictly smaller
than half the gain furnished by the width of the strip (L.2605–09, 2626–29). -/
theorem mainNoncollapsing_firstStripForcing (hFirst : Skel.P_region_ii_epsilon_part_1_proposition)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    let a := c^2
    ∀ Cbg > (0:ℝ), ∃ U > 0, ∃ VStar > 0, ∃ M > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0:ℝ) VStar, ∀ Ob rb φb : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ uIn V₀ Cbg (paperLapse n Ob) (rb ∘ toUV n) (φb ∘ toUV n) Ob rb φb →
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ob rb φb →
    ∃ e > 0, ∀ ε ∈ Ioo (0:ℝ) e,
    let t := uEps ε
    let s := vCurveEps c Λ ε t
    let D := kM uIn t s
    ∀ O R Φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O R Φ →
    HasCenterData D (phiCenterLog (cEps c ε)) O R Φ →
    (∀ w ∈ Icc t s, R (t,w) = rb (toUV n (t,w)) ∧ Φ (t,w) = (1-ε)*φb (toUV n (t,w))) →
    ∀ p ∈ firstStrip c Λ uIn ε, O p*R p-paperLapse n Ob p*rb (toUV n p) ≤
      M*ε*|p.1|^(a+1-(1-a)/2)*|p.2|^(-a) := by
  intro c a Cbg hCbg
  have ha := (b0Par_c_sq_mem n hn).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hi,hhi,_,_,_,_,_,_,_,_,η₀,hη₀,_,applyFirst⟩ :=
    hFirst n hn c (b0Par_c_pos n hn) (b0c_sq_eq n hn) Λ hΛ
  let η := min η₀ ((1-a)/8)
  have hη : 0 < η := lt_min hη₀ (div_pos (sub_pos.mpr ha.2) (by norm_num))
  have hηA : η ≤ (1-a)/8 := min_le_right _ _
  have hηa : η ≤ a := by linarith only [hηA,ha.1]
  obtain ⟨C,hC,US,hUS,VStar,hVStar,eS,heS,heSm,rows⟩ := applyFirst η ⟨hη,min_le_left _ _⟩ Cbg hCbg
  obtain ⟨UB,hUB,hUB1,eb,heb,heb16,C₀,hC₀,bg⟩ := Prio10.bd_firstStrip_standing_background hn hΛ
  obtain ⟨UD,hUD,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min (min US UB) (min UD (1/2))
  let B := max (1+C) (max C₀ (4*hi))
  have hB : 1 ≤ B := (le_add_of_nonneg_right hC.le).trans (le_max_left _ _)
  have hBC : C₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBhi : 4*hi ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB0 := zero_lt_one.trans_le hB
  let M := 4*(n:ℝ)*B^2+4*C*B^3+C*B
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨U,lt_min (lt_min hUS hUB) (lt_min hUD (by norm_num)),VStar,hVStar,M,hM,?_⟩
  intro uIn huIn V₀ hV Ob rb φb hb hs
  have inside {v : ℝ} (hv : U ≤ v) : uIn ∈ Ico (-v) 0 := ⟨(neg_le_neg hv).trans huIn.1,huIn.2⟩
  have hUB' := inside ((min_le_left _ _).trans (min_le_right _ _))
  have hUhalf := inside ((min_le_right _ _).trans (min_le_right _ _))
  have hDb := dom c (b0c_sq_eq n hn) uIn (inside ((min_le_right _ _).trans (min_le_left _ _)))
  change regionI c Λ uIn ∪ CriticalCollapse.regionII c Λ uIn = b0D uIn at hDb
  have hcB := hDb ▸ hb.2.1
  obtain ⟨_,_,row⟩ := rows uIn (inside ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨es,hes,hesc,_,_,family⟩ := row V₀ hV _ _ _ _ _ _ hb
  refine ⟨min es eb,lt_min hes heb,?_⟩
  intro ε hε t s D O R Φ hsol hcentre hTrace
  have heS' := hε.2.trans_le (min_le_left _ _)
  have heB := hε.2.le.trans (min_le_right _ _)
  have he16 := heB.trans heb16
  have he1 : ε < 1 := he16.trans_lt (by norm_num)
  have heCut := heS'.trans_le (hesc.trans (min_le_right _ _))
  have hat := ((bn01_between_iff huIn.2 (by linarith only [hUhalf.1]) hε.1).mpr heCut).1
  obtain ⟨hcε,_,_,_,_,_,_,_,_,dev,_,_,_,_,_,hCover,hStrip,_,hSolS,_,hPos,_,_,hRaw,_,src,_,_,
    _,hSrcE,_,hSrcR,hSrcP,_,hER,hEP,hTail⟩ := family ε ⟨hε.1,heS'⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPair,hRad,_⟩ := hTail
  have htv : t < s := src.hab
  have hsneg : s < 0 := vCurveEps_neg c Λ ε t hΛ ((half_pos (b0Par_c_pos n hn)).trans_le hcε.1).ne' (uEps_neg hε.1)
  let common : BackwardDevelopment 3 Λ D (dataM uIn t s) centerLine (phiCenterLog (cEps c ε)) O R Φ :=
    { domain := D, lapse := O, radius := R, scalar := Φ
      sub := Subset.rfl, relativeOpen := ⟨univ,isOpen_univ,(univ_inter _).symm⟩
      past := ⟨Subset.rfl,fun _ _ _ hp _ => hp⟩
      contains := by
        rintro p (hp|hp)
        · exact ⟨hp.2.1,hp.2.2,hp.1.le,hp.1 ▸ hp.2.2.trans htv.le⟩
        · exact ⟨hp.1 ▸ hat.le,hp.1.le,hp.1 ▸ hp.2.1,hp.2.2⟩
      solution := hsol, data := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      positive := fun p hp hoff => lt_of_le_of_ne (hcentre.1 p hp).1
        (Ne.symm fun hz => hoff ((hcentre.1 p hp).2.mp hz))
      centre := fun p hp => ⟨(hcentre.1 p hp.1).2.mpr hp.2,(hcentre.2 p hp.1 hp.2).1,
        (hcentre.2 p hp.1 hp.2).2.2.2.2.1,(hcentre.2 p hp.1 hp.2).2.1⟩ }
  obtain ⟨_,ho,hr,_⟩ := mainNoncollapsing_firstStripMatching_of_source (r := rb ∘ toUV n) (φ := φb ∘ toUV n) hΛ hat htv le_rfl
    common dev Subset.rfl hCover src (hSrcE.symm ▸ hER) (hSrcE.symm ▸ hEP) hSrcR hSrcP hTrace
  have hBgRows := (bg uIn hUB' V₀ hV.1 hs hcB ε hε.1 heB heCut).1
  let S := firstStrip c Λ uIn ε
  let TV := firstStripV n c Λ uIn ε
  let P := b0P n uIn V₀
  let b := 1-(cEps c ε)^2
  let Fe := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
  let ie := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
  let i0 := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
  let S₀ := MiscBGB.firstStripCommonDomain n c Λ ε uIn
  have hbpos : 0 < b := sub_pos.mpr ((pow_le_pow_left₀ ((half_pos (b0Par_c_pos n hn)).le.trans hcε.1) hcε.2 2).trans_lt ha.2)
  have neg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.trans_lt hsneg
  have paper (p : ℝ × ℝ) (hp : p ∈ S) : p ∈ b0D uIn := ⟨hp.1.1,(dev.sub (hStrip hp)).2.2.1,neg p hp⟩
  have hTP : TV ⊆ P := by
    rintro _ ⟨p,hp,rfl⟩
    have h := paper p hp
    exact ⟨h.1,h.2.1.trans_lt h.2.2,(b0Vchart_le_iff (by omega : 1 ≤ n) (h.2.1.trans_lt h.2.2) h.2.2).mpr h.2.1,
      (b0Vchart_neg h.2.2).le.trans hV.1.le⟩
  have hS₀P : S₀ ⊆ P := by
    rintro _ ⟨p,hp,rfl⟩
    have hS : p ∈ S := ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.trans hsneg.le⟩,hp.2.2⟩
    exact hTP ⟨p,hS,rfl⟩
  have hId : EqOn ((rb ∘ toUV n) ∘ i0) rb TV := by
    rintro _ ⟨p,hp,rfl⟩
    simp only [Function.comp_apply,i0,toUV,b0Vchart_b0vOfV (by omega : 1 ≤ n) (b0Vchart_neg (neg p hp))]
  have hread := firstStrip_frozenDifferenceReadings hn (D := dev.domain) (S := S) (P := P) (f := dev.radius) (g := rb)
    hbpos neg hStrip dev.solution.2.1 hSolS.2.1 hs.2.1 (dev.solution.2.2.2.1.of_le (by norm_num))
    (hs.2.2.2.1.of_le (by norm_num)) hTP
  have hreadE := firstStrip_powerDerivativeReadings hbpos neg hStrip dev.solution.2.1 hSolS.2.1
    (dev.solution.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 dev.radius dev.domain)
  have baseRead := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV.1 hs).2
  have unique := (MiscBGB.firstStripCommonDomain_geometry hn (b0Par_c_sq n hn) hΛ hε.1 he16 hat).1
  intro p hp
  let q := toUV n p
  let x := |p.1|
  let z := |p.2|
  let W := |q.2|
  let J := 2*(n:ℝ)*W^(2*(n:ℝ)-1)
  let Je := (b*z^(-((1-ε)*c)^2))⁻¹
  let O₀ := paperLapse n Ob p
  let v₀ := partialV (b0D uIn) (rb ∘ toUV n) p
  let ve := partialV dev.domain dev.radius p
  let re := dev.radius p
  have hq : q ∈ TV := ⟨p,hp,rfl⟩
  have hq₀ : q ∈ S₀ := ⟨p,⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩,rfl⟩
  have hqP := hTP hq
  have hpB := paper p hp
  have hpneg := neg p hp
  have hun := hpB.2.1.trans_lt hpneg
  have hx : x ≤ 1 := by dsimp only [x]; rw [abs_of_neg hun]; linarith only [hUhalf.1,hpB.1]
  have hz : z ≤ 1 := by
    dsimp only [z,x] at hx ⊢
    rw [abs_of_neg hpneg]
    rw [abs_of_neg hun] at hx
    linarith only [hx,hpB.2.1]
  have hJ : 0 < J := by
    have H := abs_pos.mpr (b0Vchart_neg (n := n) hpneg).ne
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos H _)
  have hL : J*O₀ = Ob q := mul_div_cancel₀ _ hJ.ne'
  have hd₀ : J*v₀ = partialV P rb q := by
    have h := baseRead p hpB
    change v₀ = partialV P rb q / J at h
    rw [h,mul_div_cancel₀ _ hJ.ne']
  have v₀pos : 0 < v₀ := (hDb ▸ hb.2.2.2.2.2.1) p hpB
  have O₀pos : 0 < O₀ := div_pos (hs.2.2.2.2.2.1 q hqP) hJ
  have slope₀ := Model2.partialV_subset hS₀P unique hq₀ (hs.2.2.2.1.differentiableOn (by norm_num) _ hqP)
  have hgam : Gt36.bondiGamma S₀ Ob rb q = O₀/v₀ := by
    change Ob q / partialV S₀ rb q = _
    rw [slope₀,←hd₀,←hL,mul_div_mul_left _ _ hJ.ne']
  have hbg := hBgRows q hq₀
  obtain ⟨_,rbsize,_,_,obsize,_,gsize,_⟩ := hbg
  rw [hgam] at gsize
  have hw : ie (Fe p) = p := Prod.ext rfl (negativePowerChart_inverse hbpos.ne' hpneg)
  have own := (hRaw (Fe p) (mem_image_of_mem Fe hp)).2.2.2
  change dev.lapse (ie (Fe p))/(b*(-(ie (Fe p)).2)^(b-1)) ≤ hi*x^((cEps c ε)^2) at own
  rw [hw] at own
  have den : b-1 = -((1-ε)*c)^2 := by dsimp [b,cEps]; ring
  have denEq : (b*(-p.2)^(b-1))⁻¹ = Je := by dsimp only [Je,z]; rw [abs_of_neg hpneg,den]
  rw [div_eq_mul_inv,denEq,mul_comm] at own
  have pair := hPair p hp
  obtain ⟨_,_,diffI,diffV⟩ := pair
  have rad := (hRad q hq).1
  have back : i0 q = p := Prod.ext rfl (b0vOfV_b0Vchart hn hpneg)
  change |dev.radius (i0 q) - (rb ∘ toUV n) (i0 q)| ≤ C*ε*x^(a+2-η) at rad
  rw [back] at rad
  change |(dev.lapse p/ve)⁻¹ - (paperLapse n Ob p / partialV (regionI c Λ uIn ∪ CriticalCollapse.regionII c Λ uIn) (rb ∘ toUV n) p)⁻¹| ≤ _ at diffI
  rw [hDb] at diffI
  have hve := (hreadE p hp).2.1
  change partialV (Fe '' S) (dev.radius ∘ ie) (Fe p) = (b*(-p.2)^(b-1))⁻¹*ve at hve
  rw [denEq] at hve
  have hvdiff := (hread p hp).2.1
  change differenceV TV n ε (dev.radius ∘ i0) rb q =
    partialV (Fe '' S) (dev.radius ∘ ie) (Fe p) - partialV P rb q at hvdiff
  rw [hve,←hd₀] at hvdiff
  change |differenceV TV n ε (dev.radius ∘ i0) ((rb ∘ toUV n) ∘ i0) q| ≤ _ at diffV
  unfold differenceV at hvdiff diffV
  rw [Calc.partialV_congr hId hq,hvdiff] at diffV
  have reB : re ≤ B*x := by
    have hx0 : 0 < x := abs_pos.mpr hun.ne
    have hpwr := Real.rpow_le_rpow_of_exponent_ge hx0 hx (show (1:ℝ) ≤ a+2-η by linarith only [hηa])
    rw [Real.rpow_one] at hpwr
    have h := mul_le_mul (mul_le_of_le_one_right hC.le he1.le) hpwr (Real.rpow_nonneg hx0.le _) hC.le
    have h' := mul_le_mul_of_nonneg_right (le_max_left (1+C) (max C₀ (4*hi))) hx0.le
    change rb q ≤ x at rbsize
    change |re-rb q| ≤ _ at rad
    linarith only [(abs_le.mp rad).2,h,h',rbsize]
  have H := mainNoncollapsing_firstStripPhysicalForcing (Rb := rb q) hn ⟨hε.1,he1⟩ hun hpneg hx hz
    (by rw [abs_of_neg hun,abs_of_neg (uEps_neg hε.1)]; exact neg_le_neg hp.1.2.1)
    ⟨hη.le,hηa⟩ hC.le hB O₀pos (dev.solution.2.2.2.2.2.1 _ (hStrip hp)) (hPos p hp).1.le v₀pos (hPos p hp).2
  have Orow : J*O₀ ≤ B*x^a := by
    rw [hL]
    exact obsize.trans (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg (abs_nonneg _) _))
  have Erow : Je*dev.lapse p ≤ (B/4)*x^((cEps c ε)^2) :=
    own.trans (mul_le_mul_of_nonneg_right (by linarith only [hBhi]) (Real.rpow_nonneg (abs_nonneg _) _))
  have Grow : O₀/v₀ ≤ B*x^a/(x^(a+2)+W^(2*(n:ℝ)-1)) :=
    gsize.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg (abs_nonneg _) _))
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hbound := H Orow Erow reB Grow diffV diffI rad
  change dev.lapse p*dev.radius p-O₀*rb q ≤ M*ε*x^(a+1-4*η)*z^(-a) at hbound
  change O p*R p-O₀*rb q ≤ M*ε*x^(a+1-(1-a)/2)*z^(-a)
  rw [show O p = dev.lapse p from ho (dev.sub (hStrip hp)),show R p = dev.radius p from hr (dev.sub (hStrip hp))]
  exact hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hun.ne) hx (by linarith only [hηA])) (mul_pos hM hε.1).le)
    (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.Cond
