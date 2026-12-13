module

public import CriticalCollapse.Proofs.RrChainA.ClippedBootstrapBounds
public import CriticalCollapse.Proofs.RrChainA.ClippedRadiusPhysical
public import CriticalCollapse.Proofs.RrChainA.ClippedEnergySharpen
public import CriticalCollapse.Proofs.RrChainA.ClippedGammaLocal

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Ri211 Riabc272 Ria279 Rij276

/-- RR-63B-STEPS L135–141 and F-RIA-2: the three mixed bootstrap
functionals, using clipped flux and the two 1/8 truncations. -/
noncomputable def clippedBootstrapQ (c seam : ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) : Fin 3 → (ℝ × ℝ) → ℝ :=
  ![fun p => (clippedEnergy7 D (fun q => φ q-phi c q) p.1 p.2 seam/(p.2-p.1)) /
      (max (radiusAverage D r p) (1/8)*|p.1|^((1-c^2)*(3+2*c^2)/2)),
    fun p => |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)| /
      |p.1|^((2-c^2*(c^2+1))/2),
    fun p => |partialV D r p-1/2| / |p.1|^((2-c^2*(c^2+1))/2)]

/-- R63B-3, RR-63B-STEPS L144–160: all three bootstrap improvements
hold on an available clipped-past set. The only edge estimates are
the prescribed radius and scalar flux. The coefficients are the same
in the radius transports and both nonlinear bulk estimates. -/
theorem r63b3_clippedImprove
    {D S : Set (ℝ × ℝ)} {Λ c K uIn seam FR FE N Q : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hCentreU : ∀ t, (t,t) ∈ D → partialU D r (t,t) = -(1/2))
    (hSD : S ⊆ D) (hS : S ⊆ regionK (c^2) K uIn) (hClosure : S ⊆ closure (interior D))
    (hseam : ∀ p ∈ S, p.1 ≤ seam)
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (hFR : 0 ≤ FR) (hFE : 0 ≤ FE) (hN : 1 ≤ N) (hInv : (1-c^2)⁻¹ ≤ N)
    (hEdgeR : ∀ p ∈ S, seam < p.2 →
      |partialV D r (seam,p.2)-1/2| ≤ FR*((p.2-p.1)^2*(|p.1|/|p.2|)^(c^2)))
    (hEdgeE : ∀ p ∈ S,
      (∫ t in min p.2 seam..p.2, (partialV D (fun q => φ q-phi c q) (min p.2 seam,t))^2) ≤
        FE*((p.2-p.1)*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))))
    (hInit : ∀ p ∈ S, p.1 = p.2 ∨ p.1 = seam →
      ∀ i, clippedBootstrapQ c seam D Ω r φ i p ≤ 1/2)
    (hPre : ∀ p ∈ S, ∀ i, clippedBootstrapQ c seam D Ω r φ i p ≤ 1) :
    let C := 64*(1+FR+3*|Λ|)*N
    let δ := (1-c^2)*(3+2*c^2)/2
    let β := (2-c^2*(c^2+1))/2
    16*C*K^(-c^2) ≤ Q → 48*C ≤ Q → 8*C ≤ Q →
    32*((C/c^2)*K^(-c^2)+1+2*gammaLogConstant K) ≤ Q →
    (∀ p ∈ S, |p.1| ≤ 1 ∧ |p.1|^β ≤ 1/4 ∧
      C*(K^(-c^2)*|p.1|^(2-alphaC c)) ≤ 1/64 ∧ Q*|p.1|^β ≤ 1/2) →
    (∀ p ∈ S, 4*FE*(r p*|p.1|^(2*δ)) + Q*(r p*|p.1|^(δ+2-alphaC c) +
        (r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) +
        r p*|p.1|^(1+δ/2)*Real.sqrt (Real.log (|p.1|/|p.2|))) ≤ (1/2)*r p*|p.1|^δ) →
    (∀ p ∈ S, ∀ i, clippedBootstrapQ c seam D Ω r φ i p ≤ 1/2) ∧
    (∀ p ∈ S, let X := |p.1|/|p.2|
      |partialV D r p-1/2| ≤ C*((p.2-p.1)^2*X^(c^2)) ∧
      |partialV D r p-1/2| ≤ Q*|p.1|^(2-alphaC c) ∧
      |partialU D r p+1/2| ≤ C*min ((p.2-p.1)^2*X^(c^2)) ((p.2-p.1)*|p.1|) ∧
      |r p-(p.2-p.1)/2| ≤ C*min ((p.2-p.1)^3*X^(c^2)) ((p.2-p.1)^2*|p.1|) ∧
      |partialV D r p-1/2| ≤ C*((r p)^2*X^(c^2)) ∧
      |partialU D r p+1/2| ≤ C*min ((r p)^2*X^(c^2)) (r p*|p.1|) ∧
      |r p-(p.2-p.1)/2| ≤ C*min ((r p)^3*X^(c^2)) ((r p)^2*|p.1|)) := by
  intro C δ β hI hII hL hGamma hCut hAbs
  let f := fun q => φ q-phi c q
  have hS0 : S ⊆ D0 := hSD.trans hD0
  have hprelim := r63b3_clippedPreliminary (δ := δ) (β := β) hs hdata hSD hS0 hseam hPast
    (fun p hp => (hCut p hp).2.1)
    (fun p hp => hPre p hp 0) (fun p hp => hPre p hp 1) (fun p hp => hPre p hp 2)
  have hrad := r63b3_clippedRadiusRows (d := c^2) (A := 6) hs hSD hS0 hseam hClosure hPast
    (sq_nonneg _) hc1 (by norm_num) hFR
    (fun t ht => ⟨(hdata.1 _ (hSD ht)).2.mpr rfl,
      hCentreU t (hSD ht),
      (hdata.2 _ (hSD ht) rfl).1⟩)
    (fun p hp => ⟨(hdata.1 p (hSD hp)).1,by
      have h := (hprelim p hp).2.2.2.2.2.2.1
      linarith only [h,(hS0 hp).1]⟩)
    (fun p hp => (hprelim p hp).2.2.2.2.2.2.2.2.2.2.2) hEdgeR
  have hC : 1 ≤ C := by
    have h := mul_le_mul_of_nonneg_right hN (show 0 ≤ 64*(1+FR+3*|Λ|) by positivity)
    dsimp only [C]
    nlinarith only [h,hFR,abs_nonneg Λ]
  have hCn : 0 ≤ C := zero_le_one.trans hC
  have hCoeff : FR+3*|Λ| ≤ C := by
    have h := mul_le_mul_of_nonneg_right hN (show 0 ≤ 64*(1+FR+3*|Λ|) by positivity)
    dsimp only [C]
    nlinarith only [h,hFR,abs_nonneg Λ]
  have hradius (p : ℝ × ℝ) (hp : p ∈ S) :=
    r63b3_clippedRadiusPhysical (N := N) (sub_nonneg.mpr (hS0 hp).1) (abs_nonneg p.1)
      (by positivity : 0 ≤ |p.1|/|p.2|) hc1 (hprelim p hp).2.2.2.2.2.1 hFR hN hInv
      (by simpa only [show |Λ| *6/2 = 3*|Λ| by ring] using (hrad p hp).1)
      (by simpa only [show |Λ| *6/2 = 3*|Λ| by ring] using (hrad p hp).2.1)
      (by simpa only [show |Λ| *6/2 = 3*|Λ| by ring] using (hrad p hp).2.2)
  have hCurve (p : ℝ × ℝ) (hp : p ∈ S) :
      C*(|p.1|^2*(|p.1|/|p.2|)^(c^2)) ≤ C*(K^(-(c^2))*|p.1|^(2-alphaC c)) :=
    mul_le_mul_of_nonneg_left (riaEs_region_weight (sq_nonneg _) hK (hS hp)) hCn
  have hV (p : ℝ × ℝ) (hp : p ∈ S) :
      |partialV D r p-1/2| ≤ C*((p.2-p.1)^2*(|p.1|/|p.2|)^(c^2)) ∧
      |partialV D r p-1/2| ≤ Q*|p.1|^(2-alphaC c) := by
    have hW : (p.2-p.1)^2 ≤ |p.1|^2 := by
      have h : p.2-p.1 ≤ |p.1| := by
        rw [abs_of_neg ((hS0 hp).1.trans_lt (hS0 hp).2)]
        linarith only [(hS0 hp).2]
      exact (sq_le_sq₀ (sub_nonneg.mpr (hS0 hp).1) (abs_nonneg _)).2 h
    have hCoeff' : FR+|Λ| *6/2 ≤ C := by
      simpa only [show |Λ| *6/2 = 3*|Λ| by ring] using hCoeff
    have hDV := (hrad p hp).1.trans (mul_le_mul_of_nonneg_right hCoeff' (by positivity))
    have hCK : C*K^(-c^2) ≤ Q := by
      have hh : 0 ≤ C*K^(-c^2) := by positivity
      linarith only [hI,hh]
    refine ⟨hDV,hDV.trans ?_⟩
    calc
      _ ≤ C*(|p.1|^2*(|p.1|/|p.2|)^(c^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (by positivity)) hCn
      _ ≤ C*(K^(-c^2)*|p.1|^(2-alphaC c)) := hCurve p hp
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCK (by positivity)
  refine ⟨?_,?_⟩
  · intro p hp i
    by_cases he : p.1 = p.2 ∨ p.1 = seam
    · exact hInit p hp he i
    have huv := lt_of_le_of_ne (hS0 hp).1 (not_or.mp he).1
    have hus := lt_of_le_of_ne (hseam p hp) (not_or.mp he).2
    have hv := (hS0 hp).2
    have hx := abs_pos.mpr (huv.trans hv).ne
    have hsmall := (hCurve p hp).trans (hCut p hp).2.2.1
    have ht := (hPast p hp).trans hSD
    have hP := hprelim p hp
    have hPseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ S :=
      hPast p hp ⟨le_rfl,le_min ht'.1 hus.le,ht'.2⟩
    have hG0 := (hdata.1 _ (hSD (hPseg p.1 ⟨le_rfl,huv.le⟩))).2.mpr rfl
    have hQtr := r63b3_clippedBootstrap_untruncate (Ω := Ω) (f := f) (δ := δ) (seam := seam)
      hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) huv (fun t ht' => hSD (hPseg t ht')) hG0
      hP.2.2.2.2.2.1 hP.2.2.2.1
    have hβp := Real.rpow_pos_of_pos hx β
    have hδp := Real.rpow_pos_of_pos hx δ
    have hRpos : 0 < r p := by linarith only [hP.2.2.2.2.2.1,huv]
    have hδ0 : 0 ≤ δ := by
      dsimp only [δ]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hc1.le) (by positivity)) (by norm_num)
    have hBoundary : K*|p.1|^(c^2+2) ≤ |p.2| := by
      rw [abs_of_neg hv]
      linarith only [(hS hp).2.2.2]
    have hWβ : Q*|p.1|^(2-alphaC c) ≤ (1/2)*|p.1|^β := by
      have hsplit : 2-alphaC c = β+β := by dsimp only [β,alphaC]; ring
      rw [hsplit,Real.rpow_add hx,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hCut p hp).2.2.2 hβp.le
    have hV' (q : ℝ × ℝ) (hq : q ∈ clippedDelta7 p.1 p.2 seam) :
        |partialV D r q-1/2| ≤ C*((r q)^2*(|q.1|/|q.2|)^(c^2)) :=
      (hradius q (hPast p hp hq)).2.1
    have hU' (q : ℝ × ℝ) (hq : q ∈ clippedDelta7 p.1 p.2 seam) :=
      (hradius q (hPast p hp hq)).2.2.1
    have hR' (q : ℝ × ℝ) (hq : q ∈ clippedDelta7 p.1 p.2 seam) :=
      (hradius q (hPast p hp hq)).2.2.2
    have hReq (q : ℝ × ℝ) : radius q = (q.2-q.1)/2 := rfl
    fin_cases i
    · change (clippedEnergy7 D f p.1 p.2 seam/(p.2-p.1)) /
        (max (radiusAverage D r p) (1/8)*|p.1|^δ) ≤ 1/2
      rw [hQtr.1]
      apply (div_le_iff₀ (mul_pos hRpos hδp)).2
      have he := r63b3_clippedEnergyAmplitude huv hv hus hc hc1 hC hδ0 hK
        (show (0 : ℝ) ≤ 1 by norm_num) (by simpa only [mul_assoc] using hsmall)
        hs hdata hD0 ht (fun q hq => by simpa only [mul_assoc] using hV' q hq)
        hU' (fun q hq => by simpa only [hReq] using hR' q hq)
        (fun q hq => by simpa only [one_mul] using (hprelim q (hPast p hp hq)).1) hBoundary
      have hEdge := hEdgeE p hp
      have hFlux := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show p.2-p.1 ≤ 4*r p by linarith only [hP.2.2.2.2.2.1])
        (Real.rpow_nonneg hx.le (2*δ))) hFE
      have hB1 := mul_le_mul_of_nonneg_right hI
        (show 0 ≤ r p*|p.1|^(δ+2-alphaC c) by positivity)
      have hB2 := mul_le_mul_of_nonneg_right hII
        (show 0 ≤ (r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) by positivity)
      have hB3 := mul_le_mul_of_nonneg_right hL
        (show 0 ≤ r p*|p.1|^(1+δ/2)*Real.sqrt (Real.log (|p.1|/|p.2|)) by positivity)
      simp only [Real.sqrt_one,mul_one,Prod.mk.eta] at he
      have hh := hAbs p hp
      nlinarith only [he,hEdge,hFlux,hB1,hB2,hB3,hh]
    · change |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)| /
        |p.1|^β ≤ 1/2
      rw [hQtr.2]
      apply (div_le_iff₀ hβp).2
      have h := r63b3_clippedGammaLocal huv hv hus hc hc1 hCn hδ0 hK (hCut p hp).1
        (by simpa only [mul_assoc] using hsmall) hs hdata hD0 ht
        (fun q hq => (hprelim q (hPast p hp hq)).2.2.2.1)
        (fun q hq => by simpa only [mul_assoc] using hV' q hq) hU'
        (fun q hq => by simpa only [hReq] using hR' q hq) (by simpa only [Prod.mk.eta] using hP.1) hBoundary
      have hh := h.trans ((mul_le_mul_of_nonneg_right hGamma (by positivity)).trans hWβ)
      simpa only [Prod.mk.eta] using hh
    · change |partialV D r p-1/2| / |p.1|^β ≤ 1/2
      exact (div_le_iff₀ hβp).2 ((hV p hp).2.trans hWβ)
  · intro p hp X
    have hg : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hS0 hp).1
    have hB : 0 ≤ 3*|Λ| := by positivity
    have hF : 0 ≤ FR+3*|Λ| := by positivity
    have hConvert (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        min a (b/(1-c^2)) ≤ N*min a b := by
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans hN)]
      exact le_min ((min_le_left _ _).trans (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hN)]))
        ((min_le_right _ _).trans (by
          rw [div_eq_mul_inv,mul_comm b]
          exact mul_le_mul_of_nonneg_right hInv hb))
    have hCN : (FR+3*|Λ|)*N ≤ C := by
      dsimp only [C]
      have h := mul_le_mul_of_nonneg_right
        (show FR+3*|Λ| ≤ 64*(1+FR+3*|Λ|) by linarith only [hF])
        (zero_le_one.trans hN)
      exact h
    have hBN : 3*|Λ| *N ≤ C := (mul_le_mul_of_nonneg_right
      (by linarith only [hFR] : 3*|Λ| ≤ FR+3*|Λ|) (zero_le_one.trans hN)).trans hCN
    have hScale {k a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hkn : k*N ≤ C) :
        k*min a (b/(1-c^2)) ≤ C*min a b := by
      calc
        _ ≤ k*(N*min a b) := mul_le_mul_of_nonneg_left (hConvert a b ha hb) hk
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkn (le_min ha hb)
    obtain ⟨_,hU,hR⟩ := hrad p hp
    simp only [show |Λ| *6/2 = 3*|Λ| by ring] at hU hR
    exact ⟨(hV p hp).1,(hV p hp).2,hU.trans (hScale hB (by positivity) (by positivity) hBN),
      hR.trans (hScale hF (by positivity) (by positivity) hCN),(hradius p hp).2⟩

end CriticalCollapse.RrChainA
