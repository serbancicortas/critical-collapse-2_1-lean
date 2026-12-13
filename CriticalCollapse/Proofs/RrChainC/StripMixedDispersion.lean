module

public import CriticalCollapse.Proofs.RrChainC.StripMixedBootstrapV
public import CriticalCollapse.Proofs.RrChainC.StripIncomingBootstrap
public import CriticalCollapse.Proofs.RrChainC.StripNormalizedImprovement
public import CriticalCollapse.Proofs.RrChainC.StripLogDispersion

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Geom LocRi191 Gcc258 DoubleNull Rrx294 MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.1–2.10), analytic and
continuation assembly. On a mixed development with the supplied chart,
known domain, and quantitative characteristic data, close the strip
with uniform physical-V dispersion estimates. The data and approximate
comparisons are the inputs to this assembly lemma. The choice of
constants precedes the cone and its chart. -/
theorem strip2B_mixedDispersion {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K A B C0 CI CO P : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (hΛ : Λ < 0)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hC0 : 0 ≤ C0) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let z := rho-eta
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ L > 0, ∃ U0 > 0, U0 ≤ 1 ∧
    ∀ {T uIn W b m X2 η : ℝ}, 0 < T → -U0 ≤ uIn → 0 < W → W ≤ 1 → 0 ≤ b →
      W ≤ K*T^rho → W^(2*q+2) ≤ B*T^(a+2) →
      ∀ {aCentre : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ωc rc φc : ℝ × ℝ → ℝ},
      MixedData 3 Λ uIn (-T) X2 η aCentre XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn (-T) X2) (dataM uIn (-T) X2)
        centerLine aCentre (fun p => Real.exp (mixedDatum (-T) aCentre XL p).2.1)
          (fun p => (mixedDatum (-T) aCentre XL p).1) (fun p => (mixedDatum (-T) aCentre XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      ∀ {χ χi : ℝ → ℝ}, -T < χ (-W) → χ 0 ≤ X2 →
      IsIncrDiffeoOn 4 χ χi (Icc (-W) 0) (Icc (χ (-W)) (χ 0)) →
      (kM uIn (-T) X2 ∩ {p : ℝ × ℝ | p.2 ≤ χ (-W)}) ⊆ d.domain →
      ∀ {gEnd rVEnd : ℝ → ℝ},
      let F := fun p : ℝ × ℝ => (p.1, χ p.2)
      let R := strip2 uIn (-T) (-W)
      let D := R ∩ F ⁻¹' d.domain
      let Ω := fun p => d.lapse (F p) * derivWithin χ (Icc (-W) 0) p.2
      let r := d.radius ∘ F
      let φ := d.scalar ∘ F
      let ga := stripGammaA Λ b (-T) gEnd
      let va := stripDvRA Λ b (-T) gEnd rVEnd
      (∀ v ∈ Icc (-W) 0, 0 < rVEnd v ∧
        gEnd v = Ω (-T,v)/partialV D r (-T,v) ∧ rVEnd v = partialV D r (-T,v)) →
      (∀ v ∈ Icc (-W) 0, |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
      (∀ s, (s,-W) ∈ D → |partialU D φ (s,-W)| ≤ CI*|s|^(-1 : ℝ) ∧
        |r (s,-W)-|s|/2| ≤ A*|s|^(a+2) ∧ |partialU D r (s,-W)+1/2| ≤ A*|s|^2 ∧
        |Real.log ((Ω (s,-W)/partialV D r (s,-W))/ga (s,-W))| ≤ C0*|s|^rho) →
      (∀ p ∈ R,
        (|p.1|^(a+2)+|p.2|^(2*q+1))/A ≤ va p ∧ va p ≤ A*(|p.1|^(a+2)+|p.2|^(2*q+1)) ∧
        |p.1|^a/(A*(|p.1|^(a+2)+|p.2|^(2*q+1))) ≤ ga p ∧
        ga p ≤ A*|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*q+1))) →
      (∀ p ∈ R, |p.1|^b/ga p ≤ P*(|p.2|^m+|p.1|^(b+2)) ∧
        va p ≤ P*(|p.2|^m+|p.1|^(b+2))) →
      let ψ := stripPsi (-T) (-W) φ
      let f := partialU R ψ
      let g := partialV R ψ
      R ⊆ F ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ R Ω r φ ∧
      ∀ p ∈ R,
        let γ := Ω p/partialV R r p
        0 < r p ∧ 0 < γ ∧ 0 < partialV R r p ∧
        ((∫ t in -W..p.2, g (p.1,t)^2) +
          (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ L*|p.1|^d1) ∧
        ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ L*|p.1|^d2) ∧
        abs (|p.1|^b/γ - stripInvGammaWeight Λ b (-T) gEnd p) ≤ L*|p.1|^z*(|p.2|^m+|p.1|^(b+2)) ∧
        |partialV R r p-va p| ≤ L*|p.1|^z*(|p.2|^m+|p.1|^(b+2)) := by
  intro x a q rho z d1 d2
  have HP := strip2B_scalarSourcePowers hn heta heta1
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ q ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ _ at HP
  have HZ := strip2B_A3SourcePowers hn heta heta1
  change 0 < rho ∧ 0 < z ∧ z < rho ∧ _ at HZ
  obtain ⟨C,hC,M,hM,U1,hU1,hU11,HImprove⟩ :=
    strip2B_normalizedBootstrapImprovement hn heta heta1 hΛ.le hK hA hB hC0 hCI hCO
  obtain ⟨U2,hU2,_,HEdge⟩ := strip2B_incomingFunctionals hΛ.le HP.1 HZ.1 HZ.2.2.1
    HP.2.2.2.2.1 (zero_le_one.trans hA) hC0 hM
  obtain ⟨U3,hU3,_,Hlog⟩ := strip2B_uniformRemainders (fun _ : Unit => M)
    (fun _ => z) (fun _ => HZ.2.1) (by norm_num : (0 : ℝ) < 1)
  let U0 := min U1 (min U2 U3)
  let L := max M (2*P*M)
  have h01 : U0 ≤ U1 := min_le_left _ _
  have h02 : U0 ≤ U2 := (min_le_right _ _).trans (min_le_left _ _)
  have h03 : U0 ≤ U3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨L,hM.trans_le (le_max_left _ _),U0,lt_min hU1 (lt_min hU2 hU3),h01.trans hU11,?_⟩
  intro T uIn W b m X2 η hT huIn hW hW1 hb hWidth hPower
    aCentre XL Ωc rc φc hData d hMax χ χi hs ht hχ hKnown
    gEnd rVEnd F R D Ω r φ ga va hOutData hOutScalar hN hApprox hPrinted ψ f g
  have hEnd : -T < 0 := neg_neg_of_pos hT
  have hV : -W < 0 := neg_neg_of_pos hW
  obtain ⟨hSol,hCl,hPast,hOut,hRpos,_⟩ :=
    strip2B_mixedChart d hData.u_lt hV hs ht hχ
  have hTwo := gtContU_solution_two hSol
  have hD : D ⊆ R := inter_subset_left
  have hrV := strip2B_outgoingSlopePositive hΛ.le hSol hD hPast (fun p hp => (hRpos p hp).le)
    (fun v hv => (hOutData v hv).2.2 ▸ (hOutData v hv).1)
  have hG (v : ℝ) (hv : v ∈ Icc (-W) 0) : 0 < gEnd v ∧ 0 < rVEnd v := by
    rw [(hOutData v hv).2.1]
    exact ⟨div_pos (hSol.2.2.2.2.2.1 _ (hOut v hv)) (hrV _ (hOut v hv)), (hOutData v hv).1⟩
  have hEdge := HEdge (d1 := d1) (d2 := d2) (by linarith only [huIn,h02]) hEnd hV.le hb hTwo hD hPast hrV
    (hG (-W) (left_mem_Icc.mpr hV.le)).1 (hG (-W) (left_mem_Icc.mpr hV.le)).2
    (hOutData (-W) (left_mem_Icc.mpr hV.le)).2.2.symm (fun s hs' => by
      have hU := abs_pos.mpr ((hD hs').2.1.trans_lt hEnd).ne
      have hq : 0 < |s|^(a+2) := Real.rpow_pos_of_pos hU _
      have hga := (hApprox (s,-W) (hD hs')).2.2.2
      refine ⟨hga.trans ?_,(hN s hs').2.1,(hN s hs').2.2.2⟩
      calc
        _ ≤ A*|s|^a/|s|^(a+2) := div_le_div_of_nonneg_left (by positivity) hq
          (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg (-W)) _))
        _ = _ := by rw [mul_div_assoc,← Real.rpow_sub hU,show a-(a+2) = -2 by ring])
  have hψ := (strip2B_scalarPastRegularity (a := a) (d1 := d1) (d2 := d2)
    hEnd hD hPast hSol.2.1 hTwo.2.2.2.2.1).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hFull,hFinal,hQ⟩ := strip2B_mixedBootstrapInV (C := C) hΛ hEnd hV hb hM
    HP.1 (zero_le_one.trans hC) (by linarith only [huIn,h01,hU11]) hData d hMax hs ht hχ
    hKnown hrV (fun v hv => (hOutData v hv).2) hEdge
    (fun S hSD hSP hboot =>
      HImprove hT (by linarith only [huIn,h01]) hW hW1 hb hWidth hPower
        hTwo hSD (hSD.trans hD) hSP hψ (hSD.trans hCl) (fun p hp => hrV p (hSD hp))
        hG (fun v hv =>
          let h := hOutData v (hD (hSD hv)).2.2
          ⟨h.2.1.symm,h.2.2.symm⟩)
        (fun s hp => (hN s (hSD hp)).1) (fun v hp => hOutScalar v (hD (hSD hp)).2.2)
        (fun p hp => hApprox p (hD (hSD hp)))
        (fun s hp => ⟨(hN s (hSD hp)).2.1,(hN s (hSD hp)).2.2.1⟩)
        (fun s hp => (hN s (hSD hp)).2.2.2) hboot)
  refine ⟨hFull,hFinal,?_⟩
  intro p hp
  obtain ⟨⟨hr,hγ,hVpos⟩,hImproved⟩ := hQ p hp
  have hp0 := hp.2.1.trans_lt hEnd
  have hpU := abs_pos.mpr hp0.ne
  have hpU3 : |p.1| ≤ U3 := by rw [abs_of_neg hp0]; linarith only [hp.1,huIn,h03]
  have hlog := Hlog |p.1| ⟨hpU.le,hpU3⟩ ()
  have hhalf : (1/2:ℝ)*M ≤ M := by linarith
  obtain ⟨h1,h2,h3,h4⟩ := (strip2B_functionals_iff (t := 1/2) hM hp0).mp hImproved
  have hMtoL := hhalf.trans (le_max_left M (2*P*M))
  have hadd (l : ℝ) : (1/2:ℝ)*M*|p.1|^l ≤ L*|p.1|^l :=
    mul_le_mul_of_nonneg_right hMtoL (by positivity)
  have hlog3 := h3.trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
  have hlog4 := h4.trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
  have hga := (approximateSolutionStrip_gamma_pos (Λ := Λ) hb hp.2.1 hEnd (hG p.2 hp.2.2).1).2
  have hva : 0 < va p := by
    apply lt_of_lt_of_le _ (hApprox p hp).1
    exact div_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hpU _) (by positivity))
      (zero_lt_one.trans_le hA)
  obtain ⟨h3',h4'⟩ := strip2B_printedDispersion hpU hγ hVpos hM.le hga hva
    (hPrinted p hp).1 (hPrinted p hp).2 (hlog3.trans hlog) (hlog4.trans hlog) hlog3 hlog4
  have hLV : 2*P*M*|p.1|^z*(|p.2|^m+|p.1|^(b+2)) ≤
      L*|p.1|^z*(|p.2|^m+|p.1|^(b+2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right M _) (by positivity))
      (by positivity)
  exact ⟨hr,hγ,hVpos,h1.trans (hadd d1),h2.trans (hadd d2),h3'.trans hLV,h4'.trans hLV⟩

end CriticalCollapse.RrChainC
