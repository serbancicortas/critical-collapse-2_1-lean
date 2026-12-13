module

public import CriticalCollapse.Proofs.C3Fwd.ClassicalNormalRates
public import CriticalCollapse.Proofs.C3Fwd.TotalOrderInduction
public import CriticalCollapse.Proofs.C3Fwd.FirstReferenceRate

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289 GtCt14 Gt36Q.Gluing Ode4

/-- P53G-CONV (P52-GAPS L245–273), actual ALL-order rates to the same
classical solution. Compact constants may depend on the background and
reference solution; they precede epsilon. All higher mixed and pure-u
estimates, including the extra radius order and squared lapse, are
derived internally from the source estimates. -/
theorem p53gConv_actual_all_jet_rates
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ N U Vstar : ℝ, 0 < N ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∃ φE lE rE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior a T) (fun p => Real.exp (lE p)) rE φE ∧
      (∀ p ∈ exterior a T, |p.1|/4 ≤ rE p) ∧
      (∀ ε₀ ∈ Ioo 0 (-a), ∃ C ≥ 1, ∀ ε ∈ Ioc 0 ε₀,
        let K := exteriorAux a ε₀ T
        JetDist k K (F.scalar ε) φE (C*ε^χ) ∧
        JetDist k K (fun p => Real.log (F.lapse ε p)) lE (C*ε^χ) ∧
        JetDist (k+1) K (F.radius ε) rE (C*ε^χ) ∧
        JetDist k K (F.lapse ε) (fun p => Real.exp (lE p)) (C*ε^χ)) ∧
      (∀ ε : ℝ, 0 < ε → ε < -a → ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
        ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        |iteratedDerivWithin j (fun W => F.scalar ε (u,W)) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => φE (u,W)) (Icc 0 T) V|+
        |iteratedDerivWithin j (fun W => Real.log (F.lapse ε (u,W))) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => lE (u,W)) (Icc 0 T) V|+
        |iteratedDerivWithin m (fun W => F.radius ε (u,W)) (Icc 0 T) V-
          iteratedDerivWithin m (fun W => rE (u,W)) (Icc 0 T) V| ≤ N*ε^χ) ∧
      (∀ u ∈ Ico a 0, ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        iteratedDerivWithin j (fun V => φE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] B.scalar) (u,0) ∧
        iteratedDerivWithin j (fun V => lE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0) ∧
        iteratedDerivWithin m (fun V => rE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[m] B.radius) (u,0)) := by
  obtain ⟨N,Uc,Vc,hN,hUc,hUc1,hVc,hVc1,hclass⟩ :=
    p53gConv_classical_normal_rates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨Uf,Vf,hUf,_hUf1,hVf,_hVf1,hfirst⟩ :=
    p53gConv_actual_first_jets_cauchy n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨M,Uh,Vh,_hM,hUh,_hUh1,hVh,_hVh1,hhigh⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_highBounds n k hn hk Λ κ C_H hΛ hκ hCH
  let U := min Uc (min Uf Uh)
  let V := min Vc (min Vf Vh)
  refine ⟨N,U,V,hN,lt_min hUc (lt_min hUf hUh),(min_le_left _ _).trans hUc1,
    lt_min hVc (lt_min hVf hVh),(min_le_left _ _).trans hVc1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hsol,hlow,hlim,hnormal,hmatch⟩ := hclass a T ha
    (haU.trans (min_le_left _ _)) hT (hTV.trans (min_le_left _ _)) B F
  refine ⟨φE,lE,rE,hsol,hlow,?_,hnormal,hmatch⟩
  intro ε₀ hε₀
  let D := exteriorAux a ε₀ T
  have hab : a < -ε₀ := by linarith only [hε₀.2]
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hDE : D ⊆ exterior a T := prod_mono
    (fun u hu => ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε₀.1)⟩) Subset.rfl
  have href := Model2.isDoubleNullSolution_mono hsol hDE hD
  have hrefLog : ContDiffOn ℝ k lE D := by
    simpa only [Real.log_exp] using
      (href.2.2.1.log (fun p hp => (href.2.2.2.2.2.1 p hp).ne'))
  have hrefPos : ∀ p ∈ D, ε₀/4 ≤ rE p := by
    intro p hp
    have hx : ε₀ ≤ |p.1| := by
      rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε₀.1))]
      linarith only [hp.1.2]
    exact (by linarith only [hx] : ε₀/4 ≤ |p.1|/4).trans (hlow p (hDE hp))
  have hcomp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Cr,hCr,br⟩ := p53gConv_reference_jet_bound hcomp hD (k+1) href.2.2.2.1
  obtain ⟨Cp,hCp,bp⟩ := p53gConv_reference_jet_bound hcomp hD k href.2.2.2.2.1
  obtain ⟨Cl,hCl,bl⟩ := p53gConv_reference_jet_bound hcomp hD k hrefLog
  have hrefsrc := gt20_sources href
    (fun p hp => (div_pos hε₀.1 (by norm_num)).trans_le (hrefPos p hp))
  obtain ⟨Cf,hCf,bF⟩ := p53gConv_reference_jet_bound hcomp hD (k-1) hrefsrc.1
  obtain ⟨C₁,hC₁,hfirstC⟩ := hfirst ε₀ hε₀.1
  have hfirstBound := hfirstC a T hε₀.2
    (haU.trans ((min_le_right _ _).trans (min_le_left _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_left _ _))) B F
  have firstφ := p53gConv_first_reference_rate hD
    (fun δ ε hδ hδε hεε₀ j hj p hp => by
      have hh := hfirstBound δ ε hδ hδε hεε₀ j hj p hp
      linarith only [hh,norm_nonneg (iteratedFDerivWithin ℝ j
        (fun q => Real.log (F.lapse δ q)) D p-iteratedFDerivWithin ℝ j
        (fun q => Real.log (F.lapse ε q)) D p),
        norm_nonneg (iteratedFDerivWithin ℝ j (F.radius δ) D p-iteratedFDerivWithin ℝ j (F.radius ε) D p)])
    (fun j hj => (hlim ε₀ hε₀ j hj).1)
  have firstl := p53gConv_first_reference_rate hD
    (fun δ ε hδ hδε hεε₀ j hj p hp => by
      have hh := hfirstBound δ ε hδ hδε hεε₀ j hj p hp
      linarith only [hh,norm_nonneg (iteratedFDerivWithin ℝ j (F.scalar δ) D p-
        iteratedFDerivWithin ℝ j (F.scalar ε) D p),
        norm_nonneg (iteratedFDerivWithin ℝ j (F.radius δ) D p-iteratedFDerivWithin ℝ j (F.radius ε) D p)])
    (fun j hj => (hlim ε₀ hε₀ j hj).2.1)
  have firstr := p53gConv_first_reference_rate hD
    (fun δ ε hδ hδε hεε₀ j hj p hp => by
      have hh := hfirstBound δ ε hδ hδε hεε₀ j hj p hp
      linarith only [hh,norm_nonneg (iteratedFDerivWithin ℝ j (F.scalar δ) D p-
        iteratedFDerivWithin ℝ j (F.scalar ε) D p),
        norm_nonneg (iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse δ q)) D p-
        iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) D p)])
    (fun j hj => (hlim ε₀ hε₀ j hj).2.2)
  let B₀ := 1+Cr+Cp+Cl+Cf+C₁+N
  have hB₀ : 1 ≤ B₀ := by dsimp [B₀]; linarith
  have hCrB : Cr ≤ B₀ := by dsimp [B₀]; linarith
  have hCpB : Cp ≤ B₀ := by dsimp [B₀]; linarith
  have hClB : Cl ≤ B₀ := by dsimp [B₀]; linarith
  have hCfB : Cf ≤ B₀ := by dsimp [B₀]; linarith
  have hC₁B : C₁ ≤ B₀ := by dsimp [B₀]; linarith
  have hNB : N ≤ B₀ := by dsimp [B₀]; linarith
  obtain ⟨K,hK,hind⟩ := p53gConv_total_order_induction k (by omega) Λ (ε₀/4) B₀
    (div_pos hε₀.1 (by norm_num)) hB₀
  let Be := 1+B₀+K
  have hBe : 0 ≤ Be := by dsimp [Be]; linarith
  have hKBe : K ≤ Be := by dsimp [Be]; linarith
  have hClBe : Cl ≤ Be := by dsimp [Be]; linarith
  obtain ⟨E,hE,hexp⟩ := p53gConv_exp_jet_difference k Be hBe
  let C := 1+K+E
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro ε hε
  dsimp only
  have hεa : ε < -a := hε.2.trans_lt hε₀.2
  have hsub : D ⊆ exteriorAux a ε T :=
    prod_mono (Icc_subset_Icc le_rfl (by linarith only [hε.2])) Subset.rfl
  have hs := Model2.isDoubleNullSolution_mono (F.solution ε hε.1 hεa) hsub hD
  have hrad : ∀ p ∈ D, ε₀/4 ≤ F.radius ε p := by
    intro p hp
    have hh := (hhigh a ε ε₀ T hε.1 hε.2 hε₀.2
      (haU.trans ((min_le_right _ _).trans (min_le_right _ _))) hT
      (hTV.trans ((min_le_right _ _).trans (min_le_right _ _))) B F p hp).1
    have hx : ε₀ ≤ |p.1| := by
      rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε₀.1))]; linarith only [hp.1.2]
    linarith only [hh,hx]
  have hedge (u : ℝ) (hu : u ∈ Icc a (-ε₀)) :
      F.lapse ε (u,0)=Real.exp (lE (u,0)) ∧ F.scalar ε (u,0)=φE (u,0) := by
    have huE : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε₀.1)⟩
    have hh := hmatch u huE 0 0 (by omega) (by omega)
    simp only [iteratedDerivWithin_zero,Function.iterate_zero_apply] at hh
    have hi := F.incoming ε hε.1 hεa u ⟨hu.1,hu.2.trans (by linarith only [hε.2])⟩
    have hpos := B.solution.2.2.2.2.2.1 (u,0) (B.cone u huE)
    rw [hh.2.1,Real.exp_log hpos]
    exact ⟨hi.1,hi.2.2.trans hh.1.symm⟩
  have ha1 : -a ≤ 1 := by
    have hh := (haU.trans ((min_le_left _ _).trans hUc1)).trans (by norm_num : (1/2:ℝ) ≤ 1)
    simpa only [abs_of_neg ha] using hh
  have hρ : ε^χ ∈ Icc 0 1 := ⟨Real.rpow_nonneg hε.1.le _,
    Real.rpow_le_one hε.1.le (hε.2.trans (hε₀.2.le.trans ha1)) hχ.le⟩
  have normal (j : ℕ) (hj : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialV D)^[j] (F.scalar ε)) p-((partialV D)^[j] φE) p| ≤ B₀*ε^χ ∧
      |((partialV D)^[j] (fun q => Real.log (F.lapse ε q))) p-((partialV D)^[j] lE) p| ≤ B₀*ε^χ := by
    have hpu : p.1 ∈ Icc a (-ε) := ⟨hp.1.1,hp.1.2.trans (by linarith only [hε.2])⟩
    have hh := hnormal ε hε.1 hεa p.1 hpu p.2 hp.2 j 0 hj (by omega)
    have convertJet {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ k f D) :
        ((partialV D)^[j] f) p=iteratedDerivWithin j (fun W => f (p.1,W)) (Icc 0 T) p.2 :=
      GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hD hp.1 j
        (cf.of_le (by exact_mod_cast hj)) p.2 hp.2
    rw [convertJet hs.2.2.2.2.1,convertJet href.2.2.2.2.1,
      convertJet (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')),
      convertJet hrefLog]
    have hw := mul_le_mul_of_nonneg_right hNB hρ.1
    constructor <;> linarith only [hh,hw,abs_nonneg (iteratedDerivWithin j
      (fun W => F.scalar ε (p.1,W)) (Icc 0 T) p.2-iteratedDerivWithin j
      (fun W => φE (p.1,W)) (Icc 0 T) p.2),abs_nonneg (iteratedDerivWithin j
      (fun W => Real.log (F.lapse ε (p.1,W))) (Icc 0 T) p.2-iteratedDerivWithin j
      (fun W => lE (p.1,W)) (Icc 0 T) p.2),
      abs_nonneg (iteratedDerivWithin 0 (fun W => F.radius ε (p.1,W)) (Icc 0 T) p.2-
        iteratedDerivWithin 0 (fun W => rE (p.1,W)) (Icc 0 T) p.2)]
  have hh := hind hk le_rfl hab hT (hTV.trans ((min_le_left _ _).trans hVc1)) hs href
    hrad hrefPos hedge (br.mono hCrB) (bp.mono hCpB)
    (by simpa only [Real.log_exp,D,exteriorAux] using bl.mono hClB) (bF.mono hCfB)
    (ε^χ) hρ ((firstr ε hε).mono (mul_le_mul_of_nonneg_right hC₁B hρ.1))
    ((firstφ ε hε).mono (mul_le_mul_of_nonneg_right hC₁B hρ.1))
    (by simpa only [Real.log_exp,D,exteriorAux] using (firstl ε hε).mono (mul_le_mul_of_nonneg_right hC₁B hρ.1))
    (by simpa only [Real.log_exp,D,exteriorAux] using normal)
  simp only [Real.log_exp] at hh
  have blApprox : JetDist k D (fun p => Real.log (F.lapse ε p)) (fun _ => 0) Be :=
    (hh.2.1.trans bl).mono (by dsimp [Be]; nlinarith only [hClB,mul_le_mul_of_nonneg_left hρ.2 (by linarith : 0 ≤ K)])
  have he := hexp D hD (fun p => Real.log (F.lapse ε p)) lE
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) hrefLog
    blApprox (bl.mono hClBe) (ε^χ) hρ.1
    (hh.2.1.mono (mul_le_mul_of_nonneg_right hKBe hρ.1))
  have he' : JetDist k D (F.lapse ε) (fun p => Real.exp (lE p)) (E*ε^χ) :=
    he.congr (fun p hp => Real.exp_log (hs.2.2.2.2.2.1 p hp)) (fun _ _ => rfl)
  exact ⟨hh.1.mono (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hρ.1),
    hh.2.1.mono (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hρ.1),
    hh.2.2.mono (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hρ.1),
    he'.mono (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hρ.1)⟩

end CriticalCollapse.C3Fwd
