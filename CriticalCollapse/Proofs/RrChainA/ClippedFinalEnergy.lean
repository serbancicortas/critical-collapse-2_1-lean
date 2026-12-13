module

public import CriticalCollapse.Proofs.RrChainA.ClippedEnergySharpen
public import CriticalCollapse.Proofs.Riabc272.Uniform

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Ri211 Riabc272 Ria279

/-- R63B-3(v), RR-63B-STEPS L167–170: one bound for the two
Schwarz weight coefficients exists on the compact parameter box. -/
theorem r63b3_sharpWeightUniform {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ H > 0, ∀ p ∈ campaignParameters n Λ,
      p.2^(1/2-p.1)+energyLogConstant p.2 ≤ H := by
  obtain ⟨hS,HS⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  let S := campaignParameters n Λ
  let f := fun p : ℝ × ℝ => p.2^(1/2-p.1)+energyLogConstant p.2
  have hf : ContinuousOn f S := by
    intro p hp
    have hk := (HS hp).2.2
    have hpow : ContinuousWithinAt (fun p : ℝ × ℝ => p.2^(1/2-p.1)) S p :=
      continuousWithinAt_snd.rpow (continuousWithinAt_const.sub continuousWithinAt_fst) (Or.inl hk.ne')
    have hlog : ContinuousWithinAt (fun p : ℝ × ℝ => Real.log (1/p.2)) S p :=
      (continuousWithinAt_const.div continuousWithinAt_snd hk.ne').log (one_div_ne_zero hk.ne')
    exact hpow.add (((continuousWithinAt_const.max hlog).sqrt).add continuousWithinAt_const)
  by_cases hne : S.Nonempty
  · obtain ⟨p,hp,hm⟩ := hS.exists_isMaxOn hne hf
    exact ⟨1+|f p|,by positivity,fun q hq => (hm hq).trans (by linarith [le_abs_self (f p)])⟩
  · exact ⟨1,one_pos,fun p hp => (hne ⟨p,hp⟩).elim⟩

/-- R63B-3(v), RR-63B-STEPS L166–170: the preliminary clipped energy
bound implies the sharper source energy weight. The normalized
supremum absorbs the cubic term uniformly. -/
theorem r63b3_clippedEnergySharp {D S : Set (ℝ × ℝ)}
    {Λ c K seam C F H : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hSD : S ⊆ D) (hs0 : seam < 0) (hseam : ∀ p ∈ S, p.1 ≤ seam)
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (hC : 1 ≤ C) (hF : 0 ≤ F) (hH : K^(1/2-c^2)+energyLogConstant K ≤ H)
    (hgeometry : ∀ p ∈ S, |p.1| ≤ 1 ∧ r p ≤ |p.1| ∧
      K*|p.1|^(c^2+2) ≤ |p.2| ∧ C*(K^(-c^2)*|p.1|^(2-alphaC c)) ≤ 1/64)
    (hp : ∀ p ∈ S, |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ S, |partialU D r p+1/2| ≤ C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ S, |r p-radius p| ≤ C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let E := fun p => clippedEnergy7 D (fun q => φ q-phi c q) p.1 p.2 seam
    (∀ p ∈ S, E p ≤ r p*|p.1|^δ) →
    (∀ p ∈ S,
      (∫ t in min p.2 seam..p.2, (partialV D (fun q => φ q-phi c q) (min p.2 seam,t))^2) ≤
        F*(r p*|p.1|^(2*δ))) →
    ∀ p ∈ S, E p ≤ (4*F+4*(48*C*H)^2)*(r p*|p.1|^(2*δ)) := by
  intro δ E hA1 hFlux
  let f := fun q => φ q-phi c q
  let x := fun p : ℝ × ℝ => |p.1|
  let y := fun p : ℝ × ℝ => |p.2|
  let W := fun p => r p*(x p)^(2*δ)
  let J := fun p => E p/W p
  let V := insert 0 (J '' S)
  let M := sSup V
  have hS0 := hSD.trans hD0
  have hδ : 0 < δ := (riaEs_exponent_margins hc hc1).1
  have hδMax : 7/16 ≤ 1-δ := (riaEs_exponent_margins hc hc1).2.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hR (p : ℝ × ℝ) (hp' : p ∈ S) : 0 ≤ r p := (hdata.1 p (hSD hp')).1
  have hX (p : ℝ × ℝ) (hp' : p ∈ S) : 0 < y p ∧ y p ≤ x p := by
    have hh := hS0 hp'
    refine ⟨abs_pos.mpr hh.2.ne,?_⟩
    dsimp [x,y]
    rw [abs_of_neg hh.2,abs_of_neg (hh.1.trans_lt hh.2)]
    exact neg_le_neg hh.1
  have hE0 (p : ℝ × ℝ) (hp' : p ∈ S) : 0 ≤ E p := by
    exact add_nonneg
      (intervalIntegral.integral_nonneg (hS0 hp').1 (fun _ _ => sq_nonneg _))
      (intervalIntegral.integral_nonneg (le_min (hS0 hp').1 (hseam p hp')) (fun _ _ => sq_nonneg _))
  have hdiagE (p : ℝ × ℝ) (hp' : p ∈ S) (he : p.1 = p.2) : E p = 0 := by
    dsimp only [E,clippedEnergy7]
    rw [← he,min_eq_left (hseam p hp'),intervalIntegral.integral_same,intervalIntegral.integral_same]
    simp
  have hV0 (z : ℝ) (hz : z ∈ V) : 0 ≤ z := by
    rcases hz with hz | ⟨p,hp',rfl⟩
    · simpa only [mem_singleton_iff.mp hz] using (le_rfl : (0:ℝ) ≤ 0)
    · exact div_nonneg (hE0 p hp') (mul_nonneg (hR p hp') (Real.rpow_nonneg (abs_nonneg p.1) _))
  have hB : BddAbove V := by
    let T := (|seam|^δ)⁻¹
    have hT : 0 ≤ T := by dsimp [T]; positivity
    refine ⟨T,?_⟩
    intro z hz
    rcases hz with hz | ⟨p,hp',rfl⟩
    · simpa only [mem_singleton_iff.mp hz] using hT
    by_cases hr : r p = 0
    · simp [J,W,hr,hT]
    have hpR := lt_of_le_of_ne (hR p hp') (Ne.symm hr)
    have hx := (hX p hp').1.trans_le (hX p hp').2
    have hw : 0 < W p := mul_pos hpR (Real.rpow_pos_of_pos hx _)
    apply (div_le_iff₀ hw).2
    have hPow : |seam|^δ ≤ (x p)^δ := by
      apply Real.rpow_le_rpow (abs_nonneg _)
      · dsimp [x]
        rw [abs_of_neg hs0,abs_of_neg ((hS0 hp').1.trans_lt (hS0 hp').2)]
        exact neg_le_neg (hseam p hp')
      · exact hδ.le
    have hI := (inv_le_inv₀ (Real.rpow_pos_of_pos hx δ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hs0.ne) δ)).2 hPow
    have hProd := mul_le_mul_of_nonneg_right hI hw.le
    have hEq : ((x p)^δ)⁻¹*W p = r p*(x p)^δ := by
      dsimp only [W]
      rw [show 2*δ = δ+δ by ring,Real.rpow_add hx]
      calc
        _ = r p*((x p)^δ)⁻¹*(x p)^δ*(x p)^δ := by ring
        _ = _ := by rw [mul_assoc (r p),inv_mul_cancel₀ (Real.rpow_pos_of_pos hx δ).ne',mul_one]
    rw [hEq] at hProd
    exact (hA1 p hp').trans hProd
  have hVne : V.Nonempty := ⟨0,mem_insert _ _⟩
  have hM : 0 ≤ M := le_csSup hB (mem_insert _ _)
  have hAW (p : ℝ × ℝ) (hp' : p ∈ S) : E p ≤ M*W p := by
    by_cases hr : r p = 0
    · have he := (hdata.1 p (hSD hp')).2.mp hr
      rw [hdiagE p hp' he]
      exact mul_nonneg hM (mul_nonneg (hR p hp') (Real.rpow_nonneg (abs_nonneg p.1) _))
    have hw : 0 < W p := mul_pos (lt_of_le_of_ne (hR p hp') (Ne.symm hr))
      (Real.rpow_pos_of_pos ((hX p hp').1.trans_le (hX p hp').2) _)
    exact (div_le_iff₀ hw).1 (le_csSup hB (mem_insert_of_mem _ ⟨p,hp',rfl⟩))
  have hHC : 0 ≤ H := (by unfold energyLogConstant; positivity :
    0 ≤ K^(1/2-c^2)+energyLogConstant K).trans hH
  have hMbound : ∀ z ∈ V, z ≤ F+(48*C*H)*Real.sqrt M+(1/2)*M := by
    intro z hz
    rcases hz with hz | ⟨p,hp',rfl⟩
    · rw [mem_singleton_iff.mp hz]
      positivity
    by_cases hr : r p = 0
    · simp only [J,W,hr,zero_mul,div_zero]
      positivity
    have huv := lt_of_le_of_ne (hS0 hp').1 (fun h => hr ((hdata.1 p (hSD hp')).2.mpr h))
    have hx := (hX p hp').1.trans_le (hX p hp').2
    have hy := (hX p hp').1
    have hyx := (hX p hp').2
    have hw : 0 < W p := mul_pos (lt_of_le_of_ne (hR p hp') (Ne.symm hr)) (Real.rpow_pos_of_pos hx _)
    apply (div_le_iff₀ hw).2
    by_cases he : p.1 = seam
    · have hm : min p.2 seam = p.1 := by rw [← he,min_eq_right huv.le]
      have hE : E p = ∫ t in min p.2 seam..p.2, (partialV D f (min p.2 seam,t))^2 := by
        simp only [E,f,clippedEnergy7,hm,intervalIntegral.integral_same,add_zero]
      have h := hFlux p hp'
      change (∫ t in min p.2 seam..p.2, (partialV D f (min p.2 seam,t))^2) ≤ F*W p at h
      rw [← hE] at h
      have hFC : F ≤ F+(48*C*H)*Real.sqrt M+(1/2)*M :=
        le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
      exact h.trans (mul_le_mul_of_nonneg_right hFC hw.le)
    have hcut := hgeometry p hp'
    have hc1' : C*(x p)^2*(x p/y p)^(c^2) ≤ 1/64 := by
      have hreg : p ∈ regionK (c^2) K p.1 := by
        have hv0 := (hS0 hp').2
        refine ⟨le_rfl,(hS0 hp').1.trans_lt hv0,(hS0 hp').1,?_⟩
        simpa only [y,abs_of_neg hv0,le_neg] using hcut.2.2.1
      have h := riaEs_region_weight (sq_nonneg c) hK hreg
      exact (by simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left h hC0).trans hcut.2.2.2)
    have hAmp := r63b3_clippedEnergyAmplitude huv (hS0 hp').2
      (lt_of_le_of_ne (hseam p hp') he) hc hc1 hC (show 0 ≤ 2*δ by positivity) hK hM hc1'
      hs hdata hD0 ((hPast p hp').trans hSD)
      (fun q hq' => hp q (hPast p hp' hq')) (fun q hq' => hq q (hPast p hp' hq'))
      (fun q hq' => hrr q (hPast p hp' hq')) (fun q hq' => hAW q (hPast p hp' hq')) hcut.2.2.1
    have hw1 : r p*(x p/y p)^(c^2-1/2) ≤ K^(1/2-c^2)*(x p)^δ := by
      have h := riaEs_weight_conversion hx hy hK hx.le le_rfl (by linarith only [hc]) hcut.2.2.1
      have heq : Real.sqrt (x p)*(x p)^(c^2)*(y p)^(1/2-c^2) = x p*(x p/y p)^(c^2-1/2) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_add hx,Real.div_rpow hx.le hy.le,
          div_eq_mul_inv ((x p)^(c^2-1/2)) ((y p)^(c^2-1/2)),← Real.rpow_neg hy.le]
        rw [show (1:ℝ)/2+c^2 = 1+(c^2-1/2) by ring,Real.rpow_add hx,Real.rpow_one,
          show -(c^2-1/2) = 1/2-c^2 by ring]
        ring
      rw [heq] at h
      exact (mul_le_mul_of_nonneg_right hcut.2.1 (by positivity)).trans h
    have hw2 : (x p)^(1-δ)*Real.sqrt (Real.log (x p/y p)) ≤ energyLogConstant K :=
      riaEs_log_weight hK hx hy hyx hcut.1 hc1.le hδMax hcut.2.2.1
    have hCube : 16*C*K^(-c^2)*M*(r p*(x p)^(2*δ+2-alphaC c)) ≤ (1/2)*M*W p := by
      have hc' := mul_le_mul_of_nonneg_right hcut.2.2.2 (show 0 ≤ 16*M*W p by positivity)
      rw [show 2*δ+2-alphaC c = 2*δ+(2-alphaC c) by ring,Real.rpow_add hx]
      dsimp only [W] at *
      nlinarith only [hc',mul_nonneg hM hw.le]
    have hCross1 : 48*C*Real.sqrt M*((r p)^2*(x p)^((2*δ)/2)*(x p/y p)^(c^2-1/2)) ≤
        48*C*Real.sqrt M*K^(1/2-c^2)*W p := by
      rw [show 2*δ/2 = δ by ring]
      have h := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ 48*C*Real.sqrt M*r p*(x p)^δ by
        have := hR p hp'; positivity)
      dsimp only [W]
      rw [show 2*δ = δ+δ by ring,Real.rpow_add hx]
      nlinarith only [h]
    have hCross2 : 8*C*Real.sqrt M*(r p*(x p)^(1+(2*δ)/2)*Real.sqrt (Real.log (x p/y p))) ≤
        48*C*Real.sqrt M*energyLogConstant K*W p := by
      rw [show 1+2*δ/2 = 2*δ+(1-δ) by ring,Real.rpow_add hx]
      have h := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 8*C*Real.sqrt M*W p by positivity)
      have hlog : 0 ≤ energyLogConstant K := by unfold energyLogConstant; positivity
      have hh := mul_nonneg (show 0 ≤ 40*C*Real.sqrt M*W p by positivity) hlog
      dsimp only [W] at *
      nlinarith only [h,hh]
    have hHC' := mul_le_mul_of_nonneg_right hH (show 0 ≤ 48*C*Real.sqrt M*W p by positivity)
    have hflux := hFlux p hp'
    change E (p.1,p.2) ≤ _ at hAmp
    simp only [Prod.mk.eta] at hAmp
    change E p ≤ _ 
    nlinarith only [hAmp,hflux,hCube,hCross1,hCross2,hHC']
  intro p hp'
  have hb := r63b3_energySupremumBound hVne hB hV0 hMbound (J p)
    (mem_insert_of_mem _ ⟨p,hp',rfl⟩)
  by_cases hr : r p = 0
  · have he := (hdata.1 p (hSD hp')).2.mp hr
    rw [hdiagE p hp' he,hr]
    simp
  have hw : 0 < W p := mul_pos (lt_of_le_of_ne (hR p hp') (Ne.symm hr))
    (Real.rpow_pos_of_pos ((hX p hp').1.trans_le (hX p hp').2) _)
  exact (div_le_iff₀ hw).1 hb

end CriticalCollapse.RrChainA
